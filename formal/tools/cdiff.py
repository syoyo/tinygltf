#!/usr/bin/env python3
"""Three-way differential test of the verified core:

  real C (compiled)  ==  MiniC semantics of the translated C  ==  Lean spec

Validates the trusted parts of the C-to-Lean pipeline (translator and MiniC
semantics) against the real compiler, and the spec against both.

Usage: python3 formal/tools/cdiff.py [--n N] [--seed S] [--buffers-only | --stack-only | --members-only | --dtoa-only]
"""
import concurrent.futures
import copy
from decimal import Decimal
import json
import math
import os
import random
import struct
import subprocess
import sys
import tempfile
import urllib.parse

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FORMAL = os.path.join(ROOT, "formal")


def u32(v):
    return struct.pack("<I", v & 0xFFFFFFFF)


def u64(v):
    return struct.pack("<Q", v & 0xFFFFFFFFFFFFFFFF)


def glb(rng, version):
    hdr = 12 if version == 3 else 8
    chunks = b""
    for _ in range(rng.randint(0, 4)):
        ln = rng.choice([0, 1, 3, 4, 5, 8, rng.randint(0, 40)])
        typ = rng.choice([0x4E4F534A, 0x004E4942, 0x12345678])
        payload = bytes(rng.randint(0, 255) for _ in range(ln))
        pad = (-ln) % 4 if rng.random() < 0.8 else rng.randint(0, 3)
        declared = ln if rng.random() < 0.85 else rng.choice([ln + 1, ln + 100, 2**32 - 1, 2**64 - 16])
        head = (u64(declared) if version == 3 else u32(declared)) + u32(typ)
        chunks += head + payload + b"\x20" * pad
    start = 16 if version == 3 else 12
    total = start + len(chunks)
    if rng.random() < 0.1:
        total += rng.choice([-1, 1, 4])
    head = b"glTF" + u32(version) + (u64(total) if version == 3 else u32(total))
    data = head + chunks
    if rng.random() < 0.15 and data:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.05:
        data = bytearray(data)
        if data:
            data[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
        data = bytes(data)
    return data


def cases(rng, n):
    out = []
    fixed = [b"", b"glTF", b"glTF" + u32(3) + b"\0" * 4, b"glTF" + u32(3) + b"\0" * 7,
             b"glTF" + u32(1) + u32(12), b"BAD!" + u32(2) + u32(12)]
    for d in fixed:
        out.append("frame " + d.hex())
    for _ in range(n):
        out.append("frame " + glb(rng, rng.choice([2, 2, 3, 3, 1])).hex())
    for v in [5120, 5121, 5122, 5123, 5124, 5125, 5126, 5130, 0, -1, 5131, 2**31 - 1, -2**31]:
        out.append(f"comp {v}")
        out.append(f"ncomp {v}")
    for v in [1, 2, 3, 4, 5, 32, 33, 34, 35, 36, 65, 0, -1]:
        out.append(f"ncomp {v}")
    for v in [0, 1, 2, 3, 4, 5, 16, 2**32, 2**32 + 5, 2**63, 2**64 - 1]:
        out.append(f"b64len {v}")
    for v in range(0, 256):
        out.append(f"b64char {v}")
    for h in ["64", "646174", "646174613a", "646174613a", "646174613b", "646174612c",
              "6e6f74646174613a", "646174613a78", "444154413a"]:
        out.append(f"dur {h}")
    for h in [".", "3d", "3d3d", "41", "413d", "41423d3d", "3d41", "3d413d", "41424344"]:
        out.append(f"b64trim {h}")
    for _ in range(n // 10):
        body = bytes(rng.choice(b"AB+/=") for _ in range(rng.randint(0, 12)))
        out.append("b64trim " + (body.hex() or "."))
    for bits in [0, 1, 0x3ff0000000000000, 0x3fe0000000000000, 0x8000000000000000,
                 0x3fd3333333333333, 0x3ff0000000000001, 0xbff0000000000000,
                 0x7ff8000000000000, 0x7ff0000000000000, 0x4000000000000000, 0x0000000000000001]:
        out.append(f"unit {bits:016x}")
    def jhex(k):
        return "".join(rng.choice("0123456789abcdefABCDEF") for _ in range(k))
    def jesc():
        return rng.choice(['\\"', "\\\\", "\\/", "\\b", "\\f", "\\n", "\\r", "\\t",
                           "\\u00" + jhex(2), "\\u" + rng.choice("1234567") + jhex(3),
                           "\\uD83D\\uDE00", "\\uDBFF\\uDFFF", "\\u0000", "\\u07FF", "\\uFFFF",
                           "\\u" + jhex(rng.randint(0, 4)), "\\uDC" + jhex(2), "\\uD8" + jhex(2),
                           "\\uD800\\u0041", "\\uDBFF\\uD800", "\\uD800\\x", "\\uD800\\u",
                           "\\q", "\\", "\\uZZ" + jhex(2)])
    jstr = [b"", b'"', b'""', b'"a"', b"a", b'"\\', b'"\\u', b'"\\uD83D\\uDE00"', b'"\\uD83D"',
            b'"\\uDE00"', b'"\\uD83D\\uDE0"', b'"\\u00e9"', b'"\x01"', b'"\x7f\x80\xff"']
    for _ in range(n // 4):
        parts = []
        for _ in range(rng.randint(0, 8)):
            r = rng.random()
            if r < 0.4:
                parts.append(jesc().encode())
            elif r < 0.45:
                parts.append(bytes([rng.randint(0, 0x1f)]))
            else:
                parts.append(bytes(rng.choice(b"abcxyz \x80\xc3\xa9\xff") for _ in range(rng.randint(1, 12))))
        t = b'"' + b"".join(parts) + rng.choice([b'"', b'"', b'"', b'', b'" trailing'])
        jstr.append(t)
    for t in jstr:
        out.append("jstr " + (t.hex() or "."))
    i64 = ["", "-", "0", "-0", "7", "00012", "1a", " 1", "+1", "--1", "1-", "1.0", "1e3",
           "9223372036854775807", "9223372036854775808", "-9223372036854775808",
           "-9223372036854775809", "09223372036854775807", "18446744073709551615",
           "18446744073709551616", "99999999999999999999", "922337203685477580", "-922337203685477580"]
    for _ in range(n // 4):
        k = rng.randint(1, 22)
        t = "".join(rng.choice("0123456789") for _ in range(k))
        if rng.random() < 0.4:
            t = "-" + t
        if rng.random() < 0.1:
            pos = rng.randint(0, len(t))
            t = t[:pos] + rng.choice("-+ a.e/:\x00") + t[pos:]
        i64.append(t)
    for t in i64:
        out.append("i64span " + (t.encode("latin-1").hex() or "."))
    # number narrowing: integers and doubles around every range and
    # rounding boundary, then random ones
    ints = [0, 1, -1]
    for k in (31, 32, 52, 53, 54, 55, 62, 63):
        for d in (-3, -2, -1, 0, 1, 2, 3):
            ints += [2**k + d, -(2**k) + d]
    ints += [2**62 + 2**9 * j + d for j in range(1, 6) for d in (-1, 0, 1)]
    reals = [0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 1.5, 5e-324, float("inf"), float("-inf"),
             float("nan"), 1.7976931348623157e308]
    for k in (31, 32, 52, 53, 63, 64):
        for v in (2.0**k, 2.0**k - 1, 2.0**k + 1, 2.0**k - 0.5, 2.0**k + 0.5,
                  math.nextafter(2.0**k, 0), math.nextafter(2.0**k, math.inf)):
            reals += [v, -v]
    for _ in range(n):
        ints.append(rng.randint(-(2**63), 2**63 - 1) >> rng.randint(0, 62))
        reals.append(rng.choice([1.0, -1.0]) * rng.randint(0, 2**53) * 2.0 ** rng.randint(-60, 14))
        reals.append(struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0])
    for v in ints:
        if -(2**63) <= v < 2**63:
            out.append(f"num i {v % 2**64:016x}")
    for v in reals:
        out.append("num r " + struct.pack(">d", v).hex())
    # scalar field parsers: every kind of value under "k", missing and
    # duplicated members, non-object documents
    vals = ["null", "true", "false", '""', '"k"', "[]", "[1]", "{}", '{"k":1}', "0", "-0", "-0.0",
            "1", "1.0", "1.5", "1e2", "-1", "2147483647", "2147483648", "-2147483648",
            "-2147483649", "2147483647.0", "2147483648.0", "9223372036854775807",
            "9223372036854775808", "18446744073709549568", "18446744073709549569",
            "18446744073709551615", "18446744073709551616", "1e300", "5e-324"]
    docs = [f'{{"k":{v}}}' for v in vals] + ["{}", "[]", "3", '{"kk":1,"":2,"K":3}',
            '{"a":1,"k":2}', '{"k":1,"k":"x"}', '{"k":"x","k":1}', '{"":0,"k":7}']
    for _ in range(n // 20):
        ms = [f'"{rng.choice(["k", "", "kk", "a", "l"])}":{rng.choice(vals)}'
              for _ in range(rng.randint(0, 5))]
        docs.append("{" + ",".join(ms) + "}")
    for d in docs:
        for kind in "iudb":
            for req in "01":
                out.append(f"field {kind} {req} {d.encode().hex()}")
    # strings and arrays in an arena, with budgets around the point where an
    # allocation fails (each one takes a 32-byte header plus its size)
    avals = vals + ['"abcdefg"', '"abcdefgh"', '"a\\u0000b"', '"\\u00e9"', "[1,2,3]", "[0.5,-1,2,4]",
                    '[1,"x"]', "[1.5]", "[2147483648]", '["a","bcdefghij",""]', '["a",1,null,"b"]',
                    "[null]", '[[1],"a"]']
    adocs = [f'{{"k":{v}}}' for v in avals] + ["{}", "[]", "3", '{"k":1,"k":[1]}', '{"a":0,"k":["z"]}']
    for _ in range(n // 20):
        adocs.append('{"k":[' + ",".join(rng.choice(avals) for _ in range(rng.randint(0, 6))) + "]}")
    for d in adocs:
        for kind in "snitf":
            for bud in [0, 1, rng.choice([39, 40, 41, 47, 48, 56]), rng.randint(32, 260)]:
                out.append(f"afield {kind} {rng.randint(0, 1)} {bud} {d.encode().hex()}")

    # f64: fixed exact/edge vectors plus random long decimals.  The exact
    # midpoint of 1.0 and the next double, padded to 800 digits with a
    # nonzero 801st digit, exercises the sticky-midpoint decision.
    from decimal import Decimal, getcontext
    getcontext().prec = 1200
    mid = Decimal(1) + Decimal(2) ** (-53)
    mid_digits = format(mid, "f").replace(".", "").lstrip("0")
    sticky_mid = (mid_digits + "0" * 800)[:800] + "1"
    sticky_mid_lit = sticky_mid[0] + "." + sticky_mid[1:]
    thresh = Decimal(2 ** 54 - 1) * (Decimal(2) ** 970)
    thresh_s = format(thresh, "f")
    f64 = ["0", "-0", "0.0", "-0.0", "0e-99999999999999999999",
           "1", "-1", "1.0", "-1.0", "0.1", "-0.1",
           "1e308", "-1e308", "1.7976931348623157e308", "-1.7976931348623157e308",
           "1e309", "1e400", "-1e400", "1e-400", "-1e-400",
           "2.2250738585072011e-308", "2.2250738585072012e-308",
           "5e-324", "-5e-324", "2.4703282292062328e-324",
           "2.4703282292062327e-324", "9007199254740993.0",
           sticky_mid_lit, "0." + "0" * 800 + "1",
           "1" + "0" * 800 + "e-800", "1" + "0" * 900 + "e-900",
           "-" + sticky_mid_lit, str(int(thresh) - 1), str(int(thresh) + 1),
           "1.", ".1", "1e", "1e+", "1E-", "1e+.", "01", "+1", "--1", " ",
           "123\u0000456", "1e000000000000000000000000000",
           "1e+000000000000000000000000001",
           "18446744073709551616", "9999999999999999999999999999999999999999"]
    for t in f64:
        out.append("f64 " + (t.encode("latin-1").hex() if t else "."))
    def rand_f64():
        r = rng.random()
        if r < 0.12:
            base = rng.choice(["", "1", "12", "0", "0.1", "-1.2e", "1e+", "1.2e-3x",
                               "01", "1..2", "1e++2", "-", ".", "0."])
            if rng.random() < 0.3:
                base += rng.choice(["e", "e+", "e-", "E", "."])
            return base
        k = rng.choice([1, 1, 2, 3, 16, 17, 53, 100, 767, 768, 799, 800, 801, 900,
                        rng.randint(1, 900)])
        digs = str(rng.randint(1, 9)) + "".join(str(rng.randint(0, 9)) for _ in range(k - 1))
        if rng.random() < 0.25:
            digs = digs[:k // 2] + "0" * rng.randint(1, 12) + digs[k // 2:]
        pos = rng.randint(1, len(digs))
        mant = digs[:pos] + (("." + digs[pos:]) if pos < len(digs) else "")
        if rng.random() < 0.45:
            mant = "0." + "0" * rng.randint(1, 20) + digs
        if rng.random() < 0.35:
            exp = rng.choice([-1200, -400, -350, -324, -309, -100, -1, 0, 1,
                              100, 309, 310, 400, 1200, rng.randint(-1200, 1200)])
            mant += rng.choice(["e", "E"]) + (("+" if rng.random() < 0.5 else "") +
                                               str(exp) if exp >= 0 else str(exp))
        if rng.random() < 0.5:
            mant = "-" + mant
        return mant
    for _ in range(max(20, n // 10)):
        out.append("f64 " + (rand_f64().encode("latin-1").hex() or "."))

    # doc F32 HEX ("." = empty): complete JSON document parsing.  The C side
    # uses depth_limit=100000 and parse_float32=F32; MiniC runs the translated
    # parser; the Lean side instantiates JsonTree.parseDocument.
    def doc_line(f32, bs):
        return f"doc {f32} {bs.hex() if bs else '.'}"

    doc_fixed = [
        b"", b" ", b"\t\r\n", b"null", b"true", b"false", b"nul", b"True",
        b"0", b"-0", b"1", b"-1", b"9223372036854775807",
        b"-9223372036854775808", b"9223372036854775808",
        b"-9223372036854775809", b"18446744073709551615",
        b"99999999999999999999",
        b"0.0", b"-0.0", b"0e0", b"-0e0", b" 0.0 ",
        b"0e-99999999999999999999", b"-0e99999999999999999999",
        b"1.0", b"-1.0", b"0.1", b"-0.1", b"0.30000001192092896",
        b"1.7976931348623157e308", b"1e308", b"-1e308", b"1e309",
        b"1e400", b"-1e400", b"5e-324", b"-5e-324",
        b"2.2250738585072011e-308", b"2.2250738585072012e-308",
        b"3.4028234663852886e38", b"3.4028235e38", b"3.4028236e38",
        b"3.5e38", b"-3.5e38", b"1e39", b"-1e39",
        b"1e-45", b"-1e-45", b"7e-46", b"7.1e-46", b"1e-44",
        b"1.401298464324817e-45", b"2.802596928649634e-45",
        b"1.000000059604644775390625",        # f32 midpoint 1 + 2^-24
        b"1.00000005960464477539062500001",    # just above midpoint
        b"1.00000005960464477539062499999",    # just below midpoint
        b"1.00000011920928955078125",          # exact 1 + 2^-23
        b"1.000000178813934326171875",         # next f32 midpoint
        sticky_mid_lit.encode("latin-1"),
        b"01", b"+1", b"1.", b".1", b"1e", b"1e+", b"1E-", b"--1",
        b"1e-400", b"123\x00456",
        b'""', b'"a"', b'"\\u0000"', b'"\\u00e9"',
        b'"\\uD83D\\uDE00"', b'"\\uDBFF\\uDFFF"',
        b'"\\"\\\\\\/\\b\\f\\n\\r\\t"', b'"\\uD800"', b'"\\uDC00"',
        b'"\\uD800\\u0041"', b'"\\uD83D\\uDE0"', b'"\\q"', b'"\\uZZZZ"',
        b'"\\u12"', b'"\\"', b'"\x01"', b'"\x1f"', b'"\n"',
        b'"\x7f\x80\xff"', b'"\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80"',
        b"[]", b"{}", b"[1,2,3]", b'{"a":1,"b":[true,null,"x"]}',
        b'{"":0}', b'{"a":1,"a":2}', b'{"a":1,"b":{"c":[]}}',
        b" [ 1 , -2 , 0.5 , true , false , null ] \n",
        b"[" * 20 + b"0" + b"]" * 20,
        b'{"a":' * 12 + b"1" + b"}" * 12,
        b"null x", b"true false", b"null,", b"[]]",
        b"[", b"[1,]", b"[1 2]", b'{"a":}', b'{"a":1,}',
        b'{"a" 1}', b'{"a":1', b'{"a":1]', b'"abc" "def"',
    ]

    def rand_doc_string(rng):
        parts = [b'"']
        for _ in range(rng.randint(0, 6)):
            r = rng.random()
            if r < 0.35:
                parts.append(rng.choice([
                    b'\\"', b"\\\\", b"\\/", b"\\b", b"\\f", b"\\n", b"\\r",
                    b"\\t", b"\\u0000", b"\\u00e9", b"\\u03b1",
                    b"\\uD83D\\uDE00", b"\\uDBFF\\uDFFF", b"\\u2028",
                ]))
            elif r < 0.55:
                parts.append(bytes([rng.randint(0x20, 0x7E)]))
            else:
                parts.append(rng.choice([
                    b"a", b"xyz", b"hello world", b"~!@#",
                    b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x98\x80",
                ]))
        parts.append(b'"')
        return b"".join(parts)

    def rand_doc_number(rng):
        sign = b"-" if rng.random() < 0.3 else b""
        if rng.random() < 0.35:
            if rng.random() < 0.45:
                return sign + b"0"
            k = rng.randint(1, 20)
            return sign + str(rng.randint(1, 9)).encode() + b"".join(
                str(rng.randint(0, 9)).encode() for _ in range(k - 1))
        intpart = b"0" if rng.random() < 0.35 else (
            str(rng.randint(1, 9)).encode() +
            b"".join(str(rng.randint(0, 9)).encode() for _ in range(rng.randint(0, 10))))
        frac = b""
        if rng.random() < 0.7:
            frac = b"." + b"".join(str(rng.randint(0, 9)).encode()
                                   for _ in range(rng.randint(1, 14)))
        exp = b""
        if rng.random() < 0.5:
            exp = rng.choice([b"e", b"E"])
            if rng.random() < 0.8:
                exp += rng.choice([b"", b"+", b"-"])
            exp += str(rng.choice([0, 1, 2, 10, 100, 308, 309, 310, 400, 1200,
                                   rng.randint(0, 380)])).encode()
        return sign + intpart + frac + exp

    def rand_ws(rng):
        return rng.choice([b"", b" ", b"\n", b"\t", b"\r\n", b"  "])

    def rand_doc_value(rng, depth):
        if depth <= 0 or rng.random() < 0.48:
            r = rng.random()
            if r < 0.16:
                return rng.choice([b"null", b"true", b"false"])
            if r < 0.38:
                return rand_doc_string(rng)
            if r < 0.82:
                return rand_doc_number(rng)
            return rng.choice([b"[]", b"{}"])
        if rng.random() < 0.5:
            items = [rand_doc_value(rng, depth - 1) for _ in range(rng.randint(0, 4))]
            body = (b"," + rand_ws(rng)).join(items)
            return b"[" + rand_ws(rng) + body + rand_ws(rng) + b"]"
        entries = []
        for _ in range(rng.randint(0, 4)):
            key = rand_doc_string(rng)
            val = rand_doc_value(rng, depth - 1)
            sep = rng.choice([b":", b": ", b" : ", b":\n"])
            entries.append(key + sep + val)
        body = (b"," + rand_ws(rng)).join(entries)
        return b"{" + rand_ws(rng) + body + rand_ws(rng) + b"}"

    def rand_doc(rng):
        depth = rng.choice([0, 1, 1, 2, 2, 3, 4])
        data = rand_ws(rng) + rand_doc_value(rng, depth) + rand_ws(rng)
        if rng.random() < 0.4 and data:
            mode = rng.randint(0, 4)
            if mode == 0:
                data = data[:rng.randint(0, len(data) - 1)]
            elif mode == 1:
                pos = rng.randrange(len(data))
                data = data[:pos] + data[pos + 1:]
            elif mode == 2:
                pos = rng.randrange(len(data))
                repl = rng.choice([b"[", b"]", b"{", b"}", b'"', b":", b",", b"x",
                                   b"\\", b"\x00", b"\x01", b" ", b"-"])
                data = data[:pos] + repl + data[pos + 1:]
            elif mode == 3:
                data = data + rng.choice([b"x", b" ", b",", b"]", b"}", b" 1",
                                          b"null", b"\n null"])
            else:
                data = data + rand_doc_value(rng, 0) if rng.random() < 0.5 else data
        return data

    for f32 in (0, 1):
        for d in doc_fixed:
            out.append(doc_line(f32, d))
    for _ in range(max(30, n // 10)):
        d = rand_doc(rng)
        for f32 in (0, 1):
            out.append(doc_line(f32, d))

    for i in [-2**31, -1, -2, 0, 1, 5, 2**31 - 1, 5120]:
        for n in [0, 1, 5, 5126]:
            out.append(f"idx {i} {n}")
            out.append(f"optidx {i} {n}")
    for v in [5120, 5121, 5122, 5123, 5124, 5125, 5126, 5127, 0, -1, 5130]:
        out.append(f"ct {v}")
        out.append(f"sct {v}")
    fe = [0, 1, 2, 2**63, 2**64 - 1, 2**64 - 2, 2**64 - 10, 100]
    for _ in range(n):
        o = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        l = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        c = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        out.append(f"fits {o} {l} {c}")
    strs = [".", "00", "61", "6162", "616263", "0001", "ff", "41" * 20]
    for x in strs:
        for y in strs:
            out.append(f"streq {x} {y}")
    cstrs = [s2 for s2 in strs if "00" not in s2]
    for x in strs:
        for y in cstrs:
            out.append(f"streqc {x} {y}")
        out.append(f"streqcnull {x}")
    for _ in range(n):
        r = rng.choice([0, 1, 60, 62, 63, 64, 65, 2**32 - 1, rng.randint(0, 70)])
        mk = rng.choice([0, 1, 2, 3, 0xFF, 0xFFFF, 2**32 - 1, rng.randint(0, 2**32 - 1)])
        out.append(f"specrep {r} {mk} {rng.randint(0, 12)}")
    for _ in range(n):
        o = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        l = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        c = rng.choice(fe + [rng.randint(0, 2**64 - 1)])
        out.append(f"reprange {o} {l} {c}")
    for e in list(range(0, 70)) + [rng.randint(0, 70) for _ in range(n // 10)]:
        out.append(f"idxrep {e} {rng.choice([0, 0, 1, 7])}")
    for _ in range(n):
        bud = rng.choice([0, 0, 31, 32, 64, 100, 300, 1000, 5000, 2**40, 2**64 - 1, rng.randint(0, 4000)])
        maxs = rng.choice([0, 0, 0, 1, 8, 16, 100, 2**64 - 1, rng.randint(0, 300)])
        bsz = rng.choice([0, 1, 8, 24, 64, 100, 256, rng.randint(1, 500)])
        # the C side really mallocs, so the allocator budget stays small
        rem = rng.choice([0, 40, 200, 1000, 2**20, rng.randint(0, 3000)])
        sizes = [rng.choice([0, 1, 7, 8, 9, 16, 31, 100, 255, 2**64 - 1, 2**64 - 8, 2**64 - 7,
                             2**63, rng.randint(0, 300)]) for _ in range(rng.randint(0, 12))]
        out.append("arena " + " ".join(str(x) for x in [bud, maxs, bsz, rem] + sizes))
    for _ in range(n // 2):
        # error stack: 512, 1024, ... bytes of entries and 4120-byte message blocks
        rem = rng.choice([0, 511, 512, 1535, 1536, 4119, 4120, 4631, 4632, 8752, 2**20, 2**20, rng.randint(0, 20000)])
        ops = []
        for _ in range(rng.choice([0, 1, 5, 15, 16, 17, 33, 40, rng.randint(0, 70)])):
            sev, code = rng.choice([0, 1, 2, 2, 2]), rng.randint(0, 40)
            if rng.random() < 0.4:
                ops.append(f"r{sev},{code}")
            else:
                ln = rng.choice([1, 2, 16, 64, 1024, rng.randint(1, 200)])
                k = rng.choice([ln, ln - 1, ln + 1, 0, -1, -2**31, 2**31 - 1, rng.randint(0, ln)])
                buf = bytes(rng.choice([rng.randint(1, 255), rng.randint(0, 255)]) for _ in range(ln))
                ops.append(f"t{sev},{code},{k},{buf.hex()}")
        out.append(" ".join(["errs", str(rem)] + ops))
    # a message that exactly fills a 4096-byte block, one byte less, one more
    for k in (94, 95, 96):
        out.append(f"errs 100000 t2,1,4000,{'41' * 4010} t2,2,{k},{'42' * 200} t2,3,5,{'43' * 9}")
    for _ in range(n // 2):
        bud = rng.choice([0, 100, 300, 1000, 2**40, rng.randint(0, 4000)])
        maxs = rng.choice([0, 0, 8, 16, 100, rng.randint(0, 300)])
        bsz = rng.choice([0, 8, 24, 64, 100, rng.randint(1, 300)])
        rem = rng.choice([200, 1000, 2**16, rng.randint(0, 3000)])
        strs = []
        for _ in range(rng.randint(0, 10)):
            k = rng.choice([0, 0, 1, 7, 8, 15, 16, rng.randint(0, 120)])
            strs.append("".join(f"{rng.randint(0, 255):02x}" for _ in range(k)) or "-")
        out.append("astr " + " ".join(str(x) for x in [bud, maxs, bsz, rem] + strs))
    rng.shuffle(out)
    edge = [0, 1, 3, 4, 2**32 - 1 - 20, 2**32 - 1 - 19, 2**32 - 4, 2**32, 2**64 - 1, 2**64 - 4,
            2**64 - 32, 2**64 - 29, 2**63]
    for _ in range(n):
        jl = rng.choice(edge + [rng.randint(0, 2**40)])
        bl = rng.choice(edge + [rng.randint(0, 2**40)])
        out.append(f"layout {jl} {bl} {rng.randint(0, 1)}")
    return out


B64 = "data:application/octet-stream;base64,AAECAwQFBgcICQoLDA0ODw=="
X = {"a": [1, 2.5, "s", True, None, {"k": [], "z": {}}]}


def full_document():
    """A document that uses every member the parser reads."""
    x, b64 = X, B64

    def ext(**k):
        return dict({"X_y": x}, **k)

    return {"asset":{"version":"2.0","generator":"g","minVersion":"2.0","copyright":"c","extras":x,"id":"aid"},
    "extensionsUsed":["KHR_lights_punctual","KHR_audio","MSFT_lod"],"extensionsRequired":["KHR_audio"],"thumbnails":[0],"scene":0,
    "files":[{"uri":"f","mimeType":"m"}],
    "buffers":[{"name":"b0","uri":b64,"byteLength":16,"extras":x},{"byteLength":4}],
    "bufferViews":[{"name":"v","buffer":0,"byteOffset":0,"byteLength":16,"byteStride":4,"target":34962,"extensions":ext()},{"buffer":0,"byteLength":8}],
    "accessors":[{"name":"a","bufferView":0,"byteOffset":0,"normalized":False,"componentType":5126,"count":2,"type":"SCALAR","min":[0,1.5],"max":[2],
     "sparse":{"count":1,"indices":{"bufferView":1,"byteOffset":0,"componentType":5121},"values":{"bufferView":1,"byteOffset":4}}},{"componentType":5123,"count":1,"type":"VEC3"}],
    "meshes":[{"name":"m","weights":[0.5],"primitives":[{"attributes":{"POSITION":1,"NORMAL":1},"indices":0,"material":0,"mode":4,"targets":[{"POSITION":1},{}]},{"attributes":{}}]}],
    "nodes":[{"name":"n","camera":0,"skin":0,"mesh":0,"children":[1],"weights":[1],"translation":[1,2,3],"rotation":[0,0,0,1],"scale":[1,1,2],
     "extensions":{"KHR_lights_punctual":{"light":0},"KHR_audio":{"emitter":0},"MSFT_lod":{"ids":[1]}}},{"matrix":[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]}],
    "materials":[{"name":"m","emissiveFactor":[0,0.5,1],"alphaMode":"MASK","alphaCutoff":0.25,"doubleSided":True,
     "pbrMetallicRoughness":{"baseColorFactor":[1,0.5,0,1],"metallicFactor":0.5,"roughnessFactor":1,"baseColorTexture":{"index":0,"texCoord":1},"metallicRoughnessTexture":{"index":0}},
     "normalTexture":{"index":0,"scale":2},"occlusionTexture":{"index":0,"strength":0.5},"emissiveTexture":{"index":0},"extensions":{"MSFT_lod":{"ids":[1]}}},{}],
    "textures":[{"name":"t","sampler":0,"source":0}],"samplers":[{"name":"s","minFilter":9728,"magFilter":9729,"wrapS":33071,"wrapT":10497}],
    "images":[{"name":"i","uri":"x.png"},{"bufferView":1,"mimeType":"image/png"}],
    "skins":[{"name":"k","inverseBindMatrices":0,"skeleton":0,"joints":[0,1]}],
    "animations":[{"name":"an","channels":[{"sampler":0,"target":{"node":0,"path":"translation"}}],"samplers":[{"input":0,"output":0,"interpolation":"STEP"},{"input":0,"output":1}]}],
    "cameras":[{"name":"c","type":"perspective","perspective":{"aspectRatio":1,"yfov":1,"zfar":10,"znear":0.1}},{"type":"orthographic","orthographic":{"xmag":1,"ymag":1,"zfar":2,"znear":0}}],
    "scenes":[{"name":"s","nodes":[0],"extensions":{"KHR_audio":{"emitters":[0]}}}],
    "extensions":{"KHR_lights_punctual":{"lights":[{"name":"l","type":"spot","color":[1,0,1],"intensity":2,"range":5,"spot":{"innerConeAngle":0.1,"outerConeAngle":0.5}}]},
     "KHR_audio":{"sources":[{"name":"s","uri":"u","mimeType":"audio/mpeg"},{"bufferView":1}],"emitters":[{"name":"e","type":"global","gain":0.5,"loop":True,"playing":False,"distanceModel":"d","source":0,"positional":{"coneInnerAngle":1,"coneOuterAngle":1,"coneOuterGain":1,"maxDistance":1,"refDistance":1,"rolloffFactor":1}}]}},"id":"root","extras":x}


MODEL_SUBS = [None, True, 7, -1, 3.0, 2.5, 1e300, "", "VEC4", [], ["x"], [{}], [1, 2.0], {}, {"index": 1},
              4294967296, -2147483649, "data:", "data:;base64,", "data:x;base64,QUJD", "x.bin", "2.1", "2.", "3.0",
              "perspective", 18446744073709549568.0, [None], [7, {}], {"a": 1.5}, {"a": 3}]


def model_cases(rng, n):
    """`mdl` / `mdlspec` lines: the whole of tg3__parse_from_json. Each case
    changes, removes or duplicates members of the full document. The MiniC
    interpreter only gets one small section of it."""
    out = []

    def paths(v, p):
        items = v.items() if isinstance(v, dict) else enumerate(v) if isinstance(v, list) else ()
        for k, e in items:
            if k in ("extras", "X_y"):
                continue
            yield p + [k]
            yield from paths(e, p + [k])

    def mutate(doc):
        ps = list(paths(doc, []))
        if not ps:
            return
        p = rng.choice(ps)
        q = doc
        for k in p[:-1]:
            q = q[k]
        if rng.random() < 0.45:
            del q[p[-1]]
        else:
            q[p[-1]] = copy.deepcopy(rng.choice(MODEL_SUBS))

    def enc(doc):
        return json.dumps(doc, separators=(",", ":")).encode().hex()

    out.append(f"mdlspec - 1 {enc(full_document())}")
    out.append(f"mdlspec 4 1 {enc(full_document())}")
    for _ in range(3 * n):
        doc = full_document()
        for _ in range(rng.choice([1, 1, 1, 2, 3])):
            mutate(doc)
        out.append(f"mdlspec {rng.choice(['-', '-', 'n', '4', '3', '100'])} {rng.randint(0, 1)} {enc(doc)}")
    keys = list(full_document())
    for i in range(n):
        full = full_document()
        k = keys[i % len(keys)]
        v = full[k]
        if k == "extensions":
            v = {e: {s: [rng.choice(l)] for s, l in v[e].items()} for e in [rng.choice(list(v))]}
        elif isinstance(v, list) and v and isinstance(v[0], dict):
            v = [rng.choice(v)]
        doc = {k: v}
        for _ in range(rng.choice([0, 1, 1, 2])):
            mutate(doc)
        bud = rng.choice([10**6, 10**6, 10**6, rng.randint(0, 4000), rng.randint(0, 1200)])
        out.append(f"mdl {rng.choice(['-', '-', 'n', '4', '3'])} {rng.randint(0, 1)} {bud} {enc(doc)}")
    return out


def glb_file(rng, js, bn, v3):
    """A GLB file with the JSON text `js` and the BIN chunk size `bn` (or None)."""
    def chunk(tag, d, pad):
        d += pad * (-len(d) % 4)
        return struct.pack("<QI" if v3 else "<II", len(d), tag) + d
    body = chunk(0x4E4F534A, js, b" ")
    if rng.random() < 0.1:
        body += chunk(0x12345678, b"abcd", b" ")
    if bn is not None:
        body += chunk(0x004E4942, bytes((i * 31 + 7) % 256 for i in range(bn)), b"\0")
    if v3:
        return b"glTF" + struct.pack("<IQ", 3, 16 + len(body)) + body
    return b"glTF" + struct.pack("<II", 2, 12 + len(body)) + body


def entry_cases(rng, n):
    """`entry` / `entryspec` lines: the public tg3_parse, tg3_parse_glb and
    tg3_parse_auto on whole files, some of them damaged. Reuses the documents
    of `model_cases`."""
    out = []
    for line in model_cases(rng, n):
        w = line.split()
        spec = w[0] == "mdlspec"
        js = bytes.fromhex(w[-1])
        d = js
        kind = rng.choice("ja")
        if rng.random() < 0.6:
            kind = rng.choice("gggaaj")
            d = glb_file(rng, js, rng.choice([None, 0, 4, 100, 5000]), rng.random() < 0.3)
        if rng.random() < 0.15:
            b = bytearray(d)
            for _ in range(rng.choice([1, 1, 3])):
                b[rng.randrange(min(len(b), rng.choice([24, 24, 10**6])))] = rng.choice([0, 1, 2, 3, 12, 32, 255, rng.randrange(256)])
            d = bytes(b)
        if rng.random() < 0.05:
            d = d[:rng.randrange(len(d))]
        bud = 1 << 30 if spec else rng.choice([10**7, 10**7, 10**7, rng.randint(1, 4000)])
        opt = f"{rng.choice([0, 1, 0])},{rng.randint(0, 1)},{rng.choice([0, 1, 1])},{rng.choice([0, 1, 1])},{rng.randint(0, 1)},{bud}"
        if rng.random() < 0.3:
            opt += ",0,1"  # borrow_input_buffers
        if spec and rng.random() < 0.2:
            opt = "n"
        out.append(f"{'entryspec' if spec else 'entry'} {kind} {opt} {d.hex() or '.'}")
        if not spec:
            # the same input again, now comparing the reported errors
            out.append(f"entryerr {kind} {opt} {d.hex() or '.'}")
    ok = b'{"asset":{"version":"2.0"},"scenes":[{"name":"s"}],"scene":0}'
    for d in (ok, glb_file(rng, ok, None, False), glb_file(rng, ok, 8, True), b"", b"glT", b"glTF", b"{}", b"[]", b"[1]", b"{", b"nul"):
        for kind in "jga":
            out.append(f"entry {kind} 1,1,1,1,0,10000000 {d.hex() or '.'}")
            out.append(f"entryerr {kind} 1,1,1,1,0,10000000 {d.hex() or '.'}")
            out.append(f"entryspec {kind} n {d.hex() or '.'}")
    # the default options: one arena block of 256 KiB, slow in MiniC
    out.append(f"entry a n {ok.hex()}")
    return out


def join_path(d, uri):
    """The path of an external file (`uriPath` in the specification)."""
    d = d or b""
    uri = urllib.parse.unquote_to_bytes(uri)
    return d + (b"" if d == b"" or d[-1:] in (b"/", b"\\") else b"/") + uri


def dir_of(path):
    i = max(path.rfind(b"/"), path.rfind(b"\\"))
    return b"" if i < 0 else path[:max(i, 1)]


def file_answer(tag, key, data):
    """An answer of `read_file`. With tag 2 only the path `key` gets the file."""
    return bytes([tag]) + struct.pack("<I", len(key)) + key + struct.pack("<I", len(data)) + data


def cb_cases(rng, n):
    """`cbf` / `cbferr` lines: parses with `read_file`, `free_file` and stream
    callbacks that follow a script, through all four entry points."""
    out = []

    def doc():
        bufs = []
        for _ in range(rng.choice([0, 1, 1, 2, 3])):
            b = {"byteLength": rng.choice([0, 1, 4, 16])}
            r = rng.random()
            if r < 0.75:
                b["uri"] = rng.choice(["a.bin", "d/b.bin", "../x", "/x", "c:x", "\\\\x", "a/../b", "",
                                       "a%20b.bin", "%2e%2E/x", "a/%2e./b", "%2Fx", "%5cx", "c%3ax", "a%00b", "%", "%4", "%4g%g4%41", "%25%32%30", "x%", "%c3%A9/%zz",
                                       "%41" * rng.choice([100, 1365, 4000]), "x" * rng.choice([1, 200, 4090, 4094, 4095, 4096, 5000])])
            elif r < 0.85:
                b["uri"] = "data:application/octet-stream;base64,AAAA"
            if rng.random() < 0.1:
                b["extras"] = {"k": 1}
            bufs.append(b)
        o = {"asset": {"version": "2.0"}}
        if bufs or rng.random() < 0.5:
            o["buffers"] = bufs
        if bufs and rng.random() < 0.5:
            o["bufferViews"] = [{"buffer": 0, "byteLength": rng.choice([0, 1, 4])}]
        for k, v in (("accessors", {"componentType": 5126, "count": 0, "type": "VEC3"}), ("meshes", {"primitives": [{"attributes": {}}]}),
                     ("nodes", {}), ("materials", {}), ("textures", {}), ("samplers", {}), ("images", {"uri": "i.png"}), ("skins", {"joints": [0]}),
                     ("animations", {"channels": [], "samplers": []}), ("cameras", {"type": "perspective", "perspective": {"yfov": 1, "znear": 1}}),
                     ("scenes", {"nodes": []})):
            if rng.random() < 0.25:
                o[k] = [v] * rng.choice([1, 2])
        if rng.random() < 0.2:
            o["extensions"] = {"KHR_lights_punctual": {"lights": [{"type": "point"}]}}
        return json.dumps(o).encode(), [b["uri"].encode() for b in bufs if b.get("uri") and not b["uri"].startswith("data:")]

    def answer(path, data=None):
        r = rng.random()
        if r < 0.08:
            return b"\0" + rng.randbytes(16)
        if r < 0.14:
            return b"\1" + struct.pack("<Q", rng.choice([0, 1, 2**40]))
        if data is None:
            data = rng.randbytes(rng.choice([0, 1, 4, 16, 17]))
        tag = rng.choice([2, 2, 2, 3, 255])
        key = rng.randbytes(rng.choice([0, 0, 2, 9])) if tag != 2 or rng.random() < 0.05 else path
        return file_answer(tag, key, data)

    def action():
        return b"\0" + struct.pack("<I", rng.choice([0] * 30 + [1, 2, 3, 2**32 - 1])) + rng.randbytes(12)

    for _ in range(n):
        kind = rng.choice("jgaffff")
        flags = rng.choice([1, 3, 3, 3, 4, 7, 7, 7, 0, 5, 2])
        d, uris = doc()
        if kind == "g" or (kind != "j" and rng.random() < 0.3):
            d = glb_file(rng, d, rng.choice([None, 0, 4, 100]), rng.random() < 0.3)
        if kind == "f":
            name = rng.choice([b"m.gltf", b"/m.gltf", b"d/m.gltf", b"\\m", b"", b"d/", b"d/" + b"e" * 100,
                               b"p" * rng.choice([4080, 4094, 4095, 4096, 5000]) + b"/m.gltf"])
        else:
            name = rng.choice([None, b"", b"d", b"d/", b"/", b"p" * rng.choice([4080, 4094, 4096])])
        # answers to files and to elements come in one sequence; either kind
        # of call can meet an answer that was meant for the other
        script = b""
        if kind == "f":
            script, d = answer(name, d), b""
        base = dir_of(name) if kind == "f" else name
        for u in uris:
            while flags & 4 and rng.random() < 0.6:
                script += action()
            script += answer(join_path(base, u))
        for _ in range(rng.randrange(12)):
            script += answer(b"x") if rng.random() < 0.1 else action()
        dr = "-" if name is None else name.hex() or "."
        bud = rng.choice([10**7, 10**7, 10**7, rng.randint(1, 4000)])
        opt = f"{rng.randint(0, 1)},{rng.randint(0, 1)},{rng.randint(0, 1)},{rng.randint(0, 1)},{rng.randint(0, 1)},{bud},{rng.choice([0, 0, 0, 4, 16])},{rng.choice([0, 0, 1])}"
        tail = f"{kind} {flags} {opt} {dr} {script.hex() or '.'} {d.hex() or '.'}"
        out.append("cbf " + tail)
        out.append("cbferr " + tail)
    out.append("cbf f 3 1,1,1,1,0,10000000,0 - . .")
    # a BIN chunk that is used, with and without borrow_input_buffers
    for i in range(max(24, n // 10)):
        kind, borrow, bn = "gaf"[i % 3], i // 3 % 2, rng.choice([0, 1, 4, 5, 64, 100])
        used = rng.choice([bn, bn, bn, max(0, bn - 1), bn // 2, bn + 4])
        bufs = [{"byteLength": used}]
        if rng.random() < 0.4:
            bufs.append({"byteLength": 4, "uri": "a.bin"})
        if rng.random() < 0.2:
            bufs.insert(0, {"byteLength": 3, "uri": "data:application/octet-stream;base64,AQID"})
        d = glb_file(rng, json.dumps({"asset": {"version": "2.0"}, "buffers": bufs}).encode(), bn, rng.random() < 0.3)
        script = file_answer(2, b"a.bin" if kind == "f" else b"m.glb/a.bin", rng.randbytes(4))
        if kind == "f":
            script, d = file_answer(2, b"m.glb", d) + script, b""
        tail = f"{kind} {rng.choice([1, 3, 3])} 1,1,1,1,0,10000000,0,{borrow} {b'm.glb'.hex()} {script.hex()} {d.hex() or '.'}"
        out.append("cbf " + tail)
        out.append("cbferr " + tail)
    # several files, each given only for its own path; sometimes two answers
    # are swapped or a path is slightly wrong, so that the parse has to fail
    for i in range(max(60, n // 5)):
        kind = "jaf"[i % 3]
        base = rng.choice([b"", b"d", b"d/", b"/", b"\\", b"a\\", b"/a/b", b"a/b\\c", b"..", None])
        name = base
        if kind == "f":
            name = rng.choice([b"m.gltf", b"/m.gltf", b"\\m.gltf", b"d/m.gltf", b"d\\m.gltf", b"a/b\\m", b"a\\b/m", b"//m", b"a//m", b"d/"])
            base = dir_of(name)
        us = [rng.choice(["a.bin", "b.bin", "d/a.bin", "d\\a.bin", "a", "a.bin/", "%20", "a b", "\u00e9", "a%20b", "%61.bin", "d%2Fa.bin", "%%41", "%2541", "%C3%a9", "%6", "a%", "%6f%6Fa", "%6g%6G", "%3/%3:%3@%3`", "%a0%A0%f9%F9", "%:0%/0%@0%`0%g0%G0"]) for _ in range(rng.randint(1, 4))]
        d = json.dumps({"asset": {"version": "2.0"}, "buffers": [{"byteLength": 1, "uri": u} for u in us]}).encode()
        keys = [join_path(base, u.encode()) for u in us]
        r = rng.random()
        if r < 0.1:
            rng.shuffle(keys)
        elif r < 0.3:
            j = rng.randrange(len(us))
            keys[j] = rng.choice([us[j].encode(), (base or b"") + us[j].encode(), (base or b"") + b"/" + us[j].encode(), keys[j][:-1], keys[j] + b"x", keys[j] + b"\0"])
        script = b"".join(file_answer(2, k, rng.randbytes(rng.randint(0, 5))) for k in keys)
        if kind == "f":
            script, d = file_answer(2, name, d) + script, b""
        tail = f"{kind} {rng.choice([1, 3, 3])} 1,1,1,1,0,10000000,0,0 {'-' if name is None else name.hex() or '.'} {script.hex()} {d.hex() or '.'}"
        out.append("cbf " + tail)
        out.append("cbferr " + tail)
    return out


def writer_cases(rng, n, minic_all=False):
    """`wr` lines: the writer, on models read from (mutated) documents. The
    Lean side also gets the file that C wrote, for the digits of doubles."""
    out = []

    def number():
        r = rng.random()
        if r < 0.2:
            return rng.choice([0, -0.0, 1.0, 0.5, 1e15, 1e16, 1e17, 1e21, 1e22, 1e23, 5e-324, 2.2250738585072014e-308, 1.7976931348623157e308,
                               9007199254740993, 0.1, 0.3, 2 / 3, 1 - 2**-53, 1 + 2**-52, 1e-5, 1e-4, 123456789012345680.0, 2**63, 2**53 + 0.0])
        if r < 0.5:
            x = struct.unpack("<d", rng.randbytes(8))[0]
            return x if x == x and abs(x) != float("inf") else 1.5
        if r < 0.7:
            return rng.choice([-1, 1]) * rng.getrandbits(rng.randint(1, 63))
        return round(rng.uniform(-100, 100), rng.randint(0, 6))

    def value(depth):
        r = rng.random()
        if depth and r < 0.2:
            return [value(depth - 1) for _ in range(rng.randrange(4))]
        if depth and r < 0.45:
            return {text(): value(depth - 1) for _ in range(rng.randrange(4))}
        if r < 0.6:
            return text()
        return rng.choice([None, True, False]) if r < 0.7 else number()

    def text():
        return "".join(chr(rng.choice([rng.randrange(1, 32), 34, 92, 47, 127, rng.randrange(32, 127), rng.randrange(97, 123), 233, 0x4E00, 0x1F600]))
                       for _ in range(rng.randrange(5)))

    def fill(v):
        """Other values for some numbers and extras."""
        for k, e in v.items() if isinstance(v, dict) else enumerate(v):
            if k in ("extras", "X_y"):
                v[k] = value(3)
            elif isinstance(e, float) and rng.random() < 0.5:
                v[k] = number()
            elif isinstance(e, (dict, list)):
                fill(e)

    for line in model_cases(rng, n):
        w = line.split()
        doc = json.loads(bytes.fromhex(w[-1]))
        if isinstance(doc, dict) and rng.random() < 0.8:
            fill(doc)
        d = json.dumps(doc).encode()
        if rng.random() < 0.1:  # the same members twice
            d = d[:-1] + b"," + d[1:] if len(d) > 2 else d
        if rng.random() < 0.4:
            d = glb_file(rng, d, rng.choice([None, 0, 1, 4, 5, 100]), rng.random() < 0.3)
        tag = "wr" if minic_all or w[0] == "mdl" else "wrspec"
        out.append(f"{tag} {rng.choice([0, 1, 2, 3, 4, 5, 6, 7]) + rng.choice([0, 0, 8, 24]) + rng.choice([0, 0, 0, 32])} {d.hex()}")
    # data of every length, embedded and as a BIN chunk
    for k in range(40):
        data = rng.randbytes(k)
        for fl in (0, 4, 8, 12, 24):
            d = json.dumps({"asset": {"version": "2.0"}, "buffers": [{"byteLength": k}]}).encode()
            js = d + b" " * (-len(d) % 4)
            body = struct.pack("<II", len(js), 0x4E4F534A) + js + struct.pack("<II", k, 0x004E4942) + data
            body += bytes(-len(body) % 4)
            out.append(f"wr {fl} {(b'glTF' + struct.pack('<II', 2, 12 + len(body)) + body).hex()}")
    # members that are only written sometimes, one at a time
    for sect, o in WRITER_EDGES:
        d = {"asset": {"version": "2.0"}}
        if "." in sect:
            name, key = sect.split(".")
            d["extensions"] = {name: {key: [o]}}
        else:
            d[sect] = o if sect in ("asset", "scene") else [o]
        for fl in (0, 2, 32, 34):
            out.append(f"wr {fl} {json.dumps(d).encode().hex()}")
    return out


def _writer_edges():
    ex = {"extras": 1}
    out = [("asset", {"version": "2.0", **ex}), ("scene", 0), ("skins", {"joints": []}), ("skins", {"joints": [0], "skeleton": 0}),
           ("skins", {"joints": [0], "inverseBindMatrices": 0}), ("cameras", {"type": ""}), ("scenes", {"nodes": [0]}),
           ("scenes", {"extensions": {"KHR_audio": {"emitters": [0], "x": 1}}}), ("files", {"uri": "a", "mimeType": "b", **ex})]
    pbr = [ex, {"id": "p"}, {"extensions": {"X": {}}}, {"metallicFactor": 0.5}, {"roughnessFactor": 0.5}, {"baseColorTexture": {"index": 0}},
           {"metallicRoughnessTexture": {"index": 0, "texCoord": 1}}] + [{"baseColorFactor": [0.5 if i == j else 1 for i in range(4)]} for j in range(4)]
    out += [("materials", {"pbrMetallicRoughness": p}) for p in pbr]
    out += [("materials", m) for m in [{"alphaMode": "MASK"}, {"alphaCutoff": 0.25}, {"doubleSided": True}, {"normalTexture": {"index": 0, "scale": 0}},
            {"occlusionTexture": {"index": 0, "strength": 0}}, {"emissiveTexture": {"index": 0}}, {"extensions": {"MSFT_lod": {"ids": [1], "x": 2}}}]
            + [{"emissiveFactor": [0.5 if i == j else 0 for i in range(3)]} for j in range(3)]]
    for key, dflt in (("translation", [0, 0, 0]), ("rotation", [0, 0, 0, 1]), ("scale", [1, 1, 1])):
        out += [("nodes", {key: [0.5 if i == j else x for i, x in enumerate(dflt)]}) for j in range(len(dflt))]
    out += [("nodes", m) for m in [{"mesh": 0}, {"skin": 0}, {"camera": 0}, {"weights": [0]}, {"children": [0]}, {"matrix": [0] * 16},
            {"extensions": {"KHR_lights_punctual": {"light": 0, "x": 1}, "KHR_audio": {"emitter": 0}, "MSFT_lod": {"ids": [0]}}}]]
    for t in ("perspective", "orthographic", "other"):
        out.append(("cameras", {"type": t, "perspective": {"yfov": 1, "znear": 0.5, "zfar": 2, "aspectRatio": 0.5, **ex},
                                "orthographic": {"xmag": 1, "ymag": 2, "zfar": 3, "znear": 0, "id": "o"}}))
        out.append(("cameras", {"type": t, "perspective": {"yfov": 1, "znear": 0.5, "zfar": 0, "aspectRatio": -1},
                                "orthographic": {"xmag": 0, "ymag": 0, "zfar": 0, "znear": 0}}))
    for t in ("spot", "point", ""):
        for m in ({}, {"spot": {"innerConeAngle": 0.25}}, {"spot": {"outerConeAngle": 0.5}}, {"spot": ex}, {"color": [1, 1, 0.5]},
                  {"color": [1, 0.5, 1]}, {"color": [0.5, 1, 1]}, {"intensity": 0}, {"range": 2}):
            out.append(("KHR_lights_punctual.lights", {"type": t, **m}))
    for m in [{}, ex, {"id": "p"}] + [{k: 0.5} for k in ("coneInnerAngle", "coneOuterAngle", "coneOuterGain", "maxDistance", "refDistance", "rolloffFactor")]:
        out.append(("KHR_audio.emitters", {"positional": m}))
    out += [("KHR_audio.emitters", m) for m in [{"gain": 0.5}, {"loop": True}, {"playing": True}, {"type": "a"}, {"distanceModel": "b"}, {"source": 0}]]
    out += [("KHR_audio.sources", m) for m in [{}, {"uri": "a"}, {"bufferView": 0}, {"mimeType": "b"}]]
    acc = {"componentType": 5126, "count": 1, "type": "SCALAR"}
    sp = {"count": 1, "indices": {"bufferView": 0, "componentType": 5123}, "values": {"bufferView": 0}}
    out += [("accessors", {**acc, **m}) for m in [{"normalized": True}, {"byteOffset": 4}, {"bufferView": 0}, {"min": [0]}, {"max": [0]}, {"sparse": sp},
            {"sparse": {**sp, "indices": {**sp["indices"], "byteOffset": 2, **ex}, **ex}}, {"sparse": {**sp, "values": {"bufferView": 1, "byteOffset": 2, **ex}}}]]
    bv = {"buffer": 0, "byteLength": 1}
    out += [("bufferViews", {**bv, **m}) for m in [{"byteOffset": 1}, {"byteStride": 4}, {"byteStride": 252}, {"target": 34962}]]
    out += [("samplers", m) for m in [{"wrapS": 33071}, {"wrapT": 33071}, {"minFilter": 0}, {"magFilter": 0}]]
    out += [("textures", m) for m in [{"sampler": 0}, {"source": 0}]]
    out += [("images", m) for m in [{"uri": "a"}, {"bufferView": 0, "mimeType": "b"}]]
    out += [("animations", {"channels": [{"sampler": 0, "target": t}], "samplers": [{"input": 0, "output": 1, **i}]})
            for t, i in [({"path": ""}, {}), ({"path": "scale", "node": 0, **ex}, {"interpolation": "STEP", **ex})]]
    prim = [{}, {"mode": 0}, {"indices": 0}, {"material": 0}, {"attributes": {"A": 0, "B": 1}}, {"targets": [{}, {"A": 0}]}, ex]
    out += [("meshes", {"primitives": [m]}) for m in prim] + [("meshes", {"primitives": [{}], "weights": [0]})]
    return out


WRITER_EDGES = _writer_edges()


def run_sharded(cmd, lines):
    """Run the line-in/line-out program `cmd` over `lines` in parallel shards;
    every line is an independent case, and the output order is that of `lines`."""
    k = max(1, min(8, (os.cpu_count() or 2) // 2, len(lines)))

    def one(i):
        inp = "\n".join(lines[i::k]) + "\n"
        out = subprocess.run(cmd, input=inp.encode(), capture_output=True)
        if out.returncode:
            raise SystemExit(f"cdiff: {cmd[0]} shard {i} exited {out.returncode}\n"
                             + out.stderr.decode(errors="replace"))
        res = out.stdout.decode().splitlines()
        if len(res) != len(lines[i::k]):
            raise SystemExit(f"cdiff: {cmd[0]}: {len(res)} answers for {len(lines[i::k])} cases")
        return res

    merged = [None] * len(lines)
    with concurrent.futures.ThreadPoolExecutor(k) as ex:
        for i, res in enumerate(ex.map(one, range(k))):
            merged[i::k] = res
    return merged


def writer_buffer_cases(rng, n):
    """Probe growth boundaries, allocation failure and subsequent reuse."""
    for k in (0, 1, 7, 8, 15, 16, 31, 32, 63, 64):
        for budget in (0, 7, 8, 15, 16, 23, 24, 32, 56, 512):
            yield f"wbuf {budget} {('00' * k) or '.'} 255 0061"
    for _ in range(n):
        a, b = (rng.randbytes(rng.randrange(129)).hex() or "." for _ in range(2))
        yield f"wbuf {rng.randrange(513)} {a} {rng.randrange(256)} {b}"


SER_FLOATS = [0.0, -0.0, 1.0, -1.5, 0.1, 1e20, 1e-7, 5e-324,
              1.7976931348623157e308, -2.2250738585072014e-308]


def ser_val(rng, depth):
    if depth <= 0:
        k = rng.randrange(8)
        if k == 0:
            return "null"
        if k == 1:
            return "true" if rng.randrange(2) else "false"
        if k in (2, 3):
            return str(rng.choice([0, 1, -1, 2147483647, -2147483648, 9223372036854775807,
                                   -9223372036854775808, rng.randrange(-10**12, 10**12)]))
        return repr(rng.choice(SER_FLOATS + [rng.uniform(-1e25, 1e25), rng.random()]))
    kind = rng.randrange(7)
    if kind < 4:
        return ser_val(rng, 0)
    if kind == 4:
        n = rng.randrange(0, 6)
        return "[" + ",".join(ser_val(rng, depth - 1) for _ in range(n)) + "]"
    keys = ["", "a", "key", 'q"b', "bs\\\\", "tab\\t", "nl\\n", "u\\u0001", "sp ace"]
    n = rng.randrange(0, 5)
    membs = []
    used = set()
    for i in range(n):
        k = rng.choice(keys) + ("" if rng.randrange(4) == 0 else str(i))
        if k in used:
            continue
        used.add(k)
        membs.append(json.dumps(k) + ":" + ser_val(rng, depth - 1))
    return "{" + ",".join(membs) + "}"


def ser_cases(rng, n):
    budgets = [0, 1, 7, 8, 15, 16, 23, 24, 31, 32, 63, 64, 65, 127, 512, 100000000]
    fixed = ["null", "0", '""', "[]", "{}", "[1,2,3]", '{"a":1,"b":[true,null]}',
             '1.5', '0.1', '"".length'[:0] or '"a\\u0000b"']
    for js in fixed:
        hx = js.encode().hex()
        for ind in (-1, 0, 1, 4):
            for budget in (0, 23, 64, 100000000):
                mode = 0 if ind == -1 else 1
                yield f"ser {budget} {mode} {ind} {hx}"
    for _ in range(n):
        js = ser_val(rng, rng.randrange(1, 5))
        hx = js.encode().hex() or "."
        mode = rng.randrange(2)
        ind = rng.choice([-1, 0, 1, 2, 4, 8])
        budget = rng.choice(budgets)
        yield f"ser {budget} {mode} {ind} {hx}"


def member_cases():
    """Probe both sides of each allocation in the nested writer fixtures."""
    def field(n, name):
        return [192 if n == 0 else 48*n, len(name)+1, 24]

    # The sparse child builders share the allocation budget of the root.
    records = {
        (331, 1): [2] + field(0, "name") + field(1, "byteLength")
                  + [9, 46, 46] + field(2, "uri"),
        (332, 1): [2] + field(0, "name") + field(1, "buffer") + field(2, "byteLength")
                  + field(3, "byteOffset") + field(4, "byteStride") + field(5, "target")
                  + [2] + field(6, "id"),
        (333, 1): field(0, "componentType") + field(1, "count") + [5] + field(2, "type")
                  + field(0, "count") + field(0, "bufferView") + field(1, "componentType")
                  + field(1, "indices") + field(0, "bufferView") + field(2, "values")
                  + field(3, "sparse"),
        (333, 3): [2] + field(0, "name") + field(1, "byteOffset") + field(2, "componentType")
                  + field(3, "count") + [5] + field(4, "type") + field(5, "normalized")
                  + [192] + field(6, "min") + [192, 48] + field(7, "max") + field(8, "bufferView"),
    }
    resources = {
        340: ["name", "uri", "mimeType", "id", "bufferView"],
        341: ["name", "wrapS", "wrapT", "id", "minFilter", "magFilter"],
        342: ["name", "id", "sampler", "source"],
        343: ["name", "uri", "bufferView", "mimeType", "id"],
        344: ["uri", "mimeType", "id"],
    }
    for fid, keys in resources.items():
        sizes = []
        for i, key in enumerate(keys):
            if key in ("name", "uri", "mimeType", "id"):
                sizes.append(2)
            sizes.extend(field(i, key))
        records[fid, 1] = sizes
    for fid in (331, 332, 333, *resources):
        for mode in range(3 if fid in resources else 4 if fid == 332 else 8):
            budgets = {0, 10000}
            total = 0
            for size in records.get((fid, mode), ()):
                total += size
                budgets.update((total-1, total))
            for budget in sorted(budgets):
                yield f"member {fid} {mode} {budget}"

    for fid in (315, 322, 324, 325, 326, 327, 328, 330):
        modes = {315: (0, 1), 322: (0, 1, 2), 324: (0, 1, 4, 5),
                 325: (0, 1, 4), 326: (0, 1, 2)}.get(fid, (0, 1, 2, 3))
        for mode in modes:
            budgets = {0, 10000}
            if mode == 1:
                if fid < 324:
                    seq = field(0, "extensions") + field(0, "X")
                    if fid == 322:
                        seq += [192, 48]
                    seq += field(0, "k")
                else:
                    if fid == 330:
                        offset = 4
                        seq = [2] + field(0, "version") + [4] + field(1, "generator")
                        seq += [2] + field(2, "minVersion") + [2] + field(3, "copyright")
                    elif fid >= 326:
                        offset = 1
                        seq = field(0, "index")
                    else:
                        offset = 0
                        seq = []
                        seq += field(0, "k") + [192, 48, 96, 144, 2, 192, 240, 288, 336, 1] + field(1, "X")
                    if fid >= 325:
                        seq += field(offset, "extras") + field(offset+1, "extensions")
                        seq += [2] + field(0, "X") + [2] + field(offset+2, "id")
                    if offset == 1:
                        seq += field(0, "k")
                total = 0
                for size in seq:
                    total += size
                    budgets.update((total-1, total))
            for budget in sorted(budgets):
                yield f"member {fid} {mode} {budget}"


def check_dtoa(exe, seed, n):
    """Check the C digit generator independently of the MiniC token table."""
    rng = random.Random(seed)
    # Both sides of binary and decimal exponent transitions, including
    # subnormal spacing, the last finite value and carries into a new decade.
    edges = {e << 52 for e in range(2048)}
    for e in range(-323, 309):
        edges.add(int.from_bytes(struct.pack(">d", float(f"1e{e}")), "big"))
    patterns = {(edge + delta) | sign for edge in edges for delta in range(-2, 3)
                if edge + delta >= 0 for sign in (0, 1 << 63)}
    patterns.update(rng.getrandbits(64) for _ in range(n))
    bits = sorted(patterns)
    tokens = run_sharded([exe], [f"dtoa {b:016x}" for b in bits])
    subprocess.check_call(["lake", "build", "cdiff"], cwd=FORMAL, stdout=subprocess.DEVNULL)
    driver = [os.path.join(FORMAL, ".lake", "build", "bin", "cdiff")]
    exact = run_sharded(driver, [f"dtoaref {b:016x}" for b in bits])
    for b, token, ref in zip(bits, tokens, exact):
        raw = b.to_bytes(8, "big")
        value = struct.unpack(">d", raw)[0]
        expected = repr(value)
        if math.isfinite(value):
            # JSON decoding distinguishes -0 (integer) from -0.0 (real).
            # Decimal compares the selected digits despite layout differences.
            try:
                valid = (struct.pack(">d", json.loads(token)) == raw
                         and Decimal(token) == Decimal(expected) == Decimal(ref)
                         and struct.pack(">d", json.loads(ref)) == raw)
            except (ValueError, TypeError, OverflowError):
                valid = False
        else:
            valid = token == expected and ref == "special"
        if not valid:
            raise SystemExit(f"dtoa {b:016x}: C emitted {token!r}, Lean {ref!r}, expected {expected}")
    # Exercise the translated formatter directly, without the writer oracle.
    # Interpreting bignum loops is expensive, so use a reproducible subset.
    probes = {0, 1, 2, (1 << 52) - 1, 1 << 52, 1 << 53, 0x3ff0000000000000,
              0x3ff0000000000001, 0x400921fb54442d18, 0x7fefffffffffffff,
              0x7ff0000000000000, 0x7ff8000000000000}
    probes |= {b | (1 << 63) for b in probes}
    probes.update(rng.sample(bits, min(n, 32)))
    inputs = [f"dtoa {b:016x}" for b in sorted(probes)]
    mini = run_sharded(driver, inputs)
    reference = run_sharded([exe], inputs)
    for line, c, lean in zip(inputs, reference, mini):
        if c != lean:
            raise SystemExit(f"{line}: C emitted {c!r}, MiniC emitted {lean!r}")
    records = [struct.pack("<QB", b, len(t)) + t.encode("ascii")
               for b, t in zip(sorted(probes), reference)]
    tables = [b"".join(records[i::8]) for i in range(8)]
    # Reject an incorrect spelling even behind a matching record, a
    # truncated record and an oversized entry.
    invalid = [records[0] + records[0][:-1] + b"1", records[0][:-1], bytes(8) + b"@" + bytes(64)]
    results = run_sharded(driver, ["dtoatable " + t.hex() for t in tables + invalid])
    if results != ["1"] * len(tables) + ["0"] * len(invalid):
        raise SystemExit(f"dtoa table validation failed: {results}")
    print(f"dtoa: {len(bits)} C/Lean reference/Python, {len(inputs)} C/MiniC, 0 mismatches")


def build_harness(directory):
    exe = os.path.join(directory, "cdiff_c")
    subprocess.check_call([os.environ.get("CC", "cc"), "-std=c11", "-O1", "-w",
                           "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                           "-o", exe, os.path.join(FORMAL, "tools", "cdiff_c.c")])
    return exe


def main():
    n = 300
    seed = 1
    args = sys.argv[1:]
    if "--n" in args:
        n = int(args[args.index("--n") + 1])
    if "--seed" in args:
        seed = int(args[args.index("--seed") + 1])
    if "--dtoa-only" in args:
        with tempfile.TemporaryDirectory() as d:
            check_dtoa(build_harness(d), seed, n)
        return
    rng = random.Random(seed)
    lines = []
    if "--members-only" not in args:
        if "--buffers-only" not in args and "--stack-only" not in args:
            lines = (cases(rng, n) + model_cases(rng, n) + entry_cases(rng, n)
                     + cb_cases(rng, n) + writer_cases(rng, n, "--writer-minic-all" in args))
        if "--stack-only" not in args:
            lines.extend(writer_buffer_cases(rng, n))
        # Nested callS, caller stack output, exact allocation boundaries.
        for count in range(33):
            cost = 192 + 24 * count * (count - 1) if count else 0
            for budget in sorted({0, 191, 192, max(0, cost - 1), cost, cost + 1}):
                lines.append(f"stackarr {budget} {count}")
        if "--stack-only" not in args:
            lines.extend(ser_cases(rng, n))
    if "--buffers-only" not in args and "--stack-only" not in args:
        lines.extend(member_cases())
        lines.extend(f"wopts {present} {fill}" for present in (0, 1) for fill in (0, 165, 255))
    with tempfile.TemporaryDirectory() as d:
        exe = build_harness(d)
        if not any(arg.endswith("-only") for arg in args):
            check_dtoa(exe, seed, n)
        c_out = run_sharded([exe], lines)
    subprocess.check_call(["lake", "build", "cdiff"], cwd=FORMAL, stdout=subprocess.DEVNULL)
    lean_in = []
    for l, c in zip(lines, c_out):
        if l.startswith(("wr ", "wrspec ")):
            lean_in.append(f"{l} {c.split()[0] if len(c) > 1 else '.'}")
        elif l.startswith("ser "):
            cp = c.split(" ", 1)
            refhx = cp[0]
            c = cp[1].strip()
            lean_in.append(f"{l} {refhx}")
        else:
            lean_in.append(l)
    lean_out = run_sharded([os.path.join(FORMAL, ".lake", "build", "bin", "cdiff")], lean_in)
    bad = 0
    for line, c_raw, l in zip(lines, c_out, lean_out):
        c = c_raw.split(" ", 1)[1].strip() if line.startswith("ser ") else c_raw
        if line.startswith("wrspec "):
            if c != l:
                bad += 1
                if bad <= 10:
                    print(f"MISMATCH {line[:120]}\n  C: {c}\n  spec: {l}")
            continue
        minic, spec = [x.strip() for x in l.split("|")]
        if not (c == minic == spec):
            bad += 1
            if bad <= 10:
                print(f"MISMATCH {line[:120]}\n  C:     {c}\n  MiniC: {minic}\n  spec:  {spec}")
    if len(c_out) != len(lines) or len(lean_out) != len(lines):
        print("output length mismatch")
        return 1
    full = sum(l.startswith("wrspec ") for l in lines)
    focused = sum(l.startswith("wr ") for l in lines)
    if full or focused:
        print(f"writer: {focused} C/MiniC/spec, {full} C/spec")
    print(f"cdiff: {len(lines)} cases, {bad} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
