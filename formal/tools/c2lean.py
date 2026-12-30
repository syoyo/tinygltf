#!/usr/bin/env python3
"""Translate selected functions of tiny_gltf_v3.c into the MiniC deep
embedding (formal/GlTF/C/Semantics.lean).

Input is clang's fully type-annotated AST (-ast-dump=json), so every implicit
conversion is explicit. Struct layouts (field offsets, sizeof) are obtained
by compiling and running a probe program with the same compiler/target, so
they are the layouts the real compiler uses.

Anything outside the supported subset raises an error: the translator is
part of the trusted base and must never guess.

Usage:
    python3 formal/tools/c2lean.py            # regenerate
    python3 formal/tools/c2lean.py --check    # fail if output is stale
"""
import json
import os
import re
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "tiny_gltf_v3.c")
OUT = os.path.join(ROOT, "formal", "GlTF", "C", "Gen.lean")
CLANG = os.environ.get("CLANG", "clang")
TARGET = "x86_64-linux-gnu"

# Functions forming the verified core, in dependency order.
FUNCTIONS = [
    "tg3__rd_u32le",
    "tg3__rd_u64le",
    "tg3__glb_frame_parse",
    "tg3__glb_layout",
    "tg3__wr_u32le",
    "tg3__wr_u64le",
    "tg3__glb_write_magic",
    "tg3__glb_write_header32",
    "tg3__glb_write_header64",
    "tg3__glb_write_headers",
    "tg3__glb_align4",
    # T3: small helpers
    "tg3_component_size",
    "tg3_num_components",
    "tg3_accessor_byte_stride",
    "tg3__b64_decode_char",
    "tg3__b64_decoded_len",
    "tg3__b64_decode_into",
    "tg3_is_data_uri",
    # T2: string comparison, spec masks and the index/range predicates
    "tg3__idx_ok",
    "tg3__opt_idx_ok",
    "tg3__range_fits",
    "tg3__ct_ok_for_accessor",
    "tg3__ct_ok_for_sparse_index",
    "tg3__indices_ok",
    "tg3__ranges_ok",
    "tg3__str_eq",
    "tg3__str_eq_cstr",
    "tg3__unit_interval",
    "tg3__spec_buffer_mask",
    "tg3__spec_buffer_view_mask",
    "tg3__spec_accessor_mask",
    "tg3__spec_mesh_mask",
    "tg3__spec_material_mask",
    "tg3__spec_camera_mask",
    "tg3__spec_sampler_mask",
    "tg3__spec_skin_mask",
    "tg3__spec_light_mask",
    "tg3__spec_animation_mask",
    "tg3__spec_model_mask",
    # T3: data-URI parsing (rewritten with byte indices for MiniC)
    "tg3__parse_data_uri",
    # T2: range-validation helpers (split for modular refinement)
    "tg3__buffer_ok",
    "tg3__buffer_view_ok",
    "tg3__accessor_bv_ok",
    "tg3__accessor_span_ok",
    "tg3__accessor_sparse_ok",
    "tg3__sparse_count_ok",
    "tg3__sparse_indices_ok",
    "tg3__sparse_values_ok",
    "tg3__accessor_ok",
    # T3: base64 padding trim (split out of tg3__b64_decode)
    "tg3__b64_trim_len",
    # T2: pure validation verdicts
    "tg3__spec_ok",
    "tg3__validate_code",
    # T3: allocation glue
    "tg3__b64_decode",
    "tg3__decode_data_uri",
    # T4: JSON parser helpers
    "tg3json__hex4",
    "tg3json__skip_ws",
    # T2: spec-rule reporting pass (diagnostics go to the `.sink`)
    "tg3__spec_rule_msg",
    "tg3__spec_report",
    "tg3__validate_spec",
    # T2: index reporting pass (verdicts from tg3__idx_ok / tg3__opt_idx_ok)
    "tg3__idx_rep0",
    "tg3__idx_rep1",
    "tg3__idx_rep2",
    "tg3__idx_rep3",
    "tg3__idx_rep4",
    "tg3__validate_indices",
    "tg3__rep_range",
    "tg3__validate_resources",
    "tg3__validate_model",
    # T3: the arena (user allocator callbacks are the `.alloc`/`.free` primitives)
    "tg3__arena_init",
    "tg3__arena_new_block",
    "tg3__arena_alloc",
    "tg3__arena_strdup",
    "tg3__arena_destroy",
    # T4: JSON lexer pieces
    "tg3json__parse_int64_span",
    "tg3json__set_error",
    "tg3json__sbuf_reserve",
    "tg3json__sbuf_append",
    "tg3json__sbuf_put",
    "tg3json__sbuf_utf8",
    "tg3json__str_escape",
    "tg3json__str_fail",
    "tg3json__parse_string_raw",
    # T4: exact decimal to binary64 conversion
    "tg3json__bn_zero",
    "tg3json__bn_norm",
    "tg3json__bn_copy",
    "tg3json__bn_mul_small",
    "tg3json__bn_add_small",
    "tg3json__bn_bitlen",
    "tg3json__bn_cmp",
    "tg3json__bn_shl",
    "tg3json__bn_cmp_shl",
    "tg3json__bn_sub_shl",
    "tg3json__bn_bitlen_u64",
    "tg3json__bn_bits",
    "tg3json__bn_div_rem64",
    "tg3json__bn_div_rem",
    "tg3json__bn_round",
    "tg3json__f64_scan",
    "tg3json__f64_dec_exp",
    "tg3json__f64_round",
    "tg3json__parse_f64_c",
    # T4: JSON tree/value parser and parse_float32
    "tg3json__f64_to_f32_widen_bits",
    "tg3json__init_value",
    "tg3json__parser_alloc",
    "tg3json__grow_cap",
    "tg3json__grow_parser",
    "tg3json__parse_number",
    "tg3json__parse_array",
    "tg3json__parse_object",
    "tg3json__parse_value",
    "tg3json_value_free",
    "tg3json__parse_impl",
    "tg3json_parse_n_opts",
    "tg3json_parse_n",
    "tg3json_parse",
    # T5: JSON value queries and number narrowing
    "tg3__isfinite",
    "tg3__json_is_number",
    "tg3__json_number_to_int32",
    "tg3__json_number_to_uint64",
    "tg3__json_number_to_double",
    "tg3__json_is_object",
    "tg3__json_is_array",
    "tg3json_array_size",
    "tg3json_array_get",
    "tg3json_object_get_n",
    "tg3json_object_get",
    "tg3__json_get",
    # T5: field parsers
    "tg3__json_has",
    "tg3__parse_int",
    "tg3__parse_uint64",
    "tg3__parse_double",
    "tg3__parse_bool",
    # T5: model strings and allocations
    "tg3__ctx_out_of_memory",
    "tg3__ctx_alloc",
    "tg3__ctx_str",
    "tg3__parse_string",
    "tg3__array_count_ok",
    "tg3__parse_number_array",
    "tg3__parse_int_array",
    "tg3__parse_number_to_fixed",
    "tg3__parse_string_array",
    # T5: object parsers
    "tg3__zero",
    "tg3__model_init",
    "tg3json_object_size",
    "tg3json_object_at",
    "tg3__json_to_value",
    "tg3__parse_extensions",
    "tg3__parse_extras_and_extensions",
    "tg3__init_texture_info",
    "tg3__init_normal_texture_info",
    "tg3__init_occlusion_texture_info",
    "tg3__init_pbr",
    "tg3__init_node",
    "tg3_gltf_version_supported",
    "tg3__parse_asset",
    "tg3__parse_texture_info",
    "tg3__parse_normal_texture_info",
    "tg3__parse_occlusion_texture_info",
    "tg3__accessor_type_from_string",
    "tg3__parse_accessor_sparse",
    "tg3__parse_accessor_type",
    "tg3__parse_accessor",
    "tg3__u64_fits_size",
    "tg3__parse_buffer_bin",
    "tg3__parse_buffer_data_uri",
    "tg3__parse_buffer",
    "tg3__parse_buffer_view",
    "tg3__parse_image",
    "tg3__parse_sampler",
    "tg3__parse_texture",
    "tg3__parse_material",
    "tg3__parse_attributes",
    "tg3__parse_targets",
    "tg3__parse_primitive",
    "tg3__parse_primitives",
    "tg3__parse_mesh",
    "tg3__parse_node",
    "tg3__parse_skin",
    "tg3__parse_animation_channel",
    "tg3__parse_animation_sampler",
    "tg3__parse_animation_channels",
    "tg3__parse_animation_samplers",
    "tg3__parse_animation",
    "tg3__parse_camera",
    "tg3__parse_scene",
    "tg3__parse_light",
    "tg3__parse_audio_source",
    "tg3__parse_file",
    "tg3__parse_audio_emitter",
    "tg3__parse_files",
    "tg3__parse_buffers",
    "tg3__parse_buffer_views",
    "tg3__parse_accessors",
    "tg3__parse_meshes",
    "tg3__parse_nodes",
    "tg3__parse_materials",
    "tg3__parse_textures",
    "tg3__parse_samplers",
    "tg3__parse_images",
    "tg3__parse_skins",
    "tg3__parse_animations",
    "tg3__parse_cameras",
    "tg3__parse_scenes",
    "tg3__parse_lights",
    "tg3__parse_audio_sources",
    "tg3__parse_audio_emitters",
    "tg3__parse_khr_extensions",
    "tg3__parse_from_json",
    # T6: the public parse functions without their stack objects
    "tg3_parse_options_init",
    "tg3__arena_create",
    "tg3__json_parse_options_from_tg3",
    "tg3__glb_frame_error",
    "tg3__parse_ctx_init",
    "tg3__parse_text",
    "tg3__parse_json_core",
    "tg3__parse_glb_core",
    "tg3__parse_auto_core",
    # error stack
    "tg3__error_store_msg",
    "tg3__error_reserve",
    "tg3__error_record",
    "tg3__error_record_text",
    "tg3_error_stack_init",
    "tg3_error_stack_free",
    "tg3_errors_has_error",
    "tg3_errors_count",
    "tg3_errors_get",
    # files and streaming
    "tg3__uri_is_safe",
    "tg3__external_path",
    "tg3__free_external_file",
    "tg3__load_external_file",
    "tg3__parse_buffer_file",
    "tg3__stream_asset",
    "tg3__stream_buffers",
    "tg3__stream_buffer_views",
    "tg3__stream_accessors",
    "tg3__stream_meshes",
    "tg3__stream_nodes",
    "tg3__stream_materials",
    "tg3__stream_textures",
    "tg3__stream_samplers",
    "tg3__stream_images",
    "tg3__stream_skins",
    "tg3__stream_animations",
    "tg3__stream_cameras",
    "tg3__stream_scenes",
    "tg3__stream_lights",
    "tg3__dir_len",
    "tg3__parse_file_core",
    # percent-encoded URIs
    "tg3__hex_digit",
    "tg3__percent_decode",
    # T7: writer helpers
    "tg3__b64_char",
    "tg3__b64_encode",
    # T7: JSON tree construction helpers (appended to keep existing ids stable)
    "tg3json__copy_value_raw",
    "tg3json__strndup_local",
    "tg3json__reserve_bytes",
    "tg3json__reserve_bytes_parser",
    "tg3json__buf_append",
    "tg3json__buf_putc",
    "tg3json_value_init_null",
    "tg3json_value_init_bool",
    "tg3json_value_init_int",
    "tg3json_value_init_real",
    "tg3json_value_init_string_n",
    "tg3json_value_init_array",
    "tg3json_value_init_object",
    "tg3json_object_get_mut_n",
    "tg3json_object_get_mut",
    "tg3json_object_set_take_n",
    "tg3json_object_set_take",
    "tg3json_array_append_take",
    "tg3json_value_init_string",
    "tg3json__indent",
    "tg3json__itoa",
    "tg3json__utoa",
    "tg3json__write_exp",
    "tg3json__format_decimal_digits",
    "tg3json__hex_lower",
    "tg3json__json_escape_byte",
    "tg3json__is_nan_bits",
    "tg3json__is_inf_bits",
    "tg3json__real_token_is_nonfinite",
    "tg3json__stringify_quoted",
    "tg3json__dtoa_special_bits",
    "tg3json__write_sep_indent",
    "tg3json__close_container",
    "tg3json__write_real_token",
    "tg3json__write_int_token",
    "tg3json__write_lit_token",
    "tg3json__write_colon_sep",
    "tg3json__write_string_token",
    "tg3json__write_open_bracket",
    "tg3json__write_real_token_at",
    "tg3json__write_key_colon",
    "tg3__json_set_take",
    "tg3__json_push_take",
    "tg3__json_tree_has_nonfinite",
    "tg3json__stringify_value_ex",
    "tg3json_stringify",
    "tg3json_stringify_pretty",
    "tg3json__stringify_result",
    # T7: model serializer helpers
    "tg3__json_set_int",
    "tg3__json_set_real",
    "tg3__json_set_bool",
    "tg3__json_set_string_n",
    "tg3__json_set_string",
    "tg3__json_array_append_int",
    "tg3__json_array_append_real",
    "tg3__json_ensure_object",
    "tg3__json_ensure_ext",
    "tg3__json_ensure_array",
    "tg3__serialize_str",
    "tg3__serialize_req_str",
    "tg3__serialize_int",
    "tg3__serialize_uint64",
    "tg3__serialize_double",
    "tg3__serialize_ext_int",
    "tg3__serialize_bool",
    "tg3__json_from_double_array",
    "tg3__json_from_int_array",
    "tg3__json_from_string_array",
    "tg3__serialize_double_array",
    "tg3__serialize_int_array",
    "tg3__serialize_ext_int_array",
    "tg3__serialize_string_array",
    "tg3__value_to_json",
    "tg3__serialize_extras_ext",
    "tg3__serialize_texture_info",
    "tg3__serialize_normal_texture_info",
    "tg3__serialize_occlusion_texture_info",
    "tg3_write_options_init",
    "tg3__serialize_asset",
    "tg3__serialize_buffer",
    "tg3__serialize_buffer_view",
    "tg3__serialize_accessor",
    "tg3__serialize_sparse_indices",
    "tg3__serialize_sparse_values",
    "tg3__serialize_sparse",
    "tg3__accessor_type_to_string",
    "tg3__make_buffer_uri",
    "tg3__serialize_embedded_uri",
    "tg3__serialize_image",
    "tg3__serialize_sampler",
    "tg3__serialize_texture",
    "tg3__serialize_audio_source",
    "tg3__serialize_file",
    "tg3__serialize_pbr",
    "tg3__serialize_material",
    "tg3__serialize_attributes",
    "tg3__serialize_targets",
    "tg3__serialize_primitive",
    "tg3__serialize_primitives",
    "tg3__serialize_mesh",
    "tg3__serialize_node",
    "tg3__serialize_skin",
    "tg3__serialize_channel",
    "tg3__serialize_anim_sampler",
    "tg3__serialize_channels",
    "tg3__serialize_anim_samplers",
    "tg3__serialize_animation",
    "tg3__serialize_perspective",
    "tg3__serialize_orthographic",
    "tg3__serialize_camera",
    "tg3__serialize_scene",
    "tg3__serialize_spot",
    "tg3__serialize_light",
    "tg3__serialize_positional",
    "tg3__serialize_audio_emitter",
    "tg3__serialize_model",
    "tg3_write_to_memory",
    "tg3__serialize_channel_target",
    "tg3__serialize_joints",
    "tg3json__bn_scale10",
    "tg3json__dtoa_c",
]

# Functions outside the proof: the JSON writer. They get ids that are not in `Gen.prog`, and calling an unknown
# function is UB in MiniC, so every theorem has to show that they are not
# reached. Only plain statement-level calls to them are accepted.
EXTERNAL = {"tg3__store_original_json": 1000000}

# External diagnostic functions: statement-level calls become MiniC `.sink`
# (arguments evaluated, no modelled effect). Anything else that is not
# translated is still rejected.
SINKS = ("tg3__error_push", "tg3__error_pushf")

# The allocator wrappers of the JSON lexer and the error stack, plus the libc
# `malloc`/`free` used by the writer's output buffers: MiniC `.alloc` /
# `.freeAny` primitives (their bodies are the trust boundary, like the arena's
# user callbacks).
JSON_ALLOC = {"tg3json__mem_alloc": "alloc", "tg3json__mem_free": "free",
              "tg3json__mem_free_any": "freeAny",
              "tg3__sys_alloc": "alloc", "tg3__sys_free": "freeAny",
              "malloc": "alloc", "free": "freeAny"}

# String literals live in one read-only block at this index.
LIT_BLOCK = 4096

INT_TYPES = {
    "unsigned char": (8, False), "signed char": (8, True), "char": (8, True),
    "unsigned short": (16, False), "short": (16, True),
    "unsigned int": (32, False), "int": (32, True),
    "unsigned long": (64, False), "long": (64, True),
    "unsigned long long": (64, False), "long long": (64, True),
    "_Bool": (8, False),
}


def const_int(node, enums=None):
    """Integer value of a constant expression node."""
    if isinstance(node, dict):
        if "value" in node and node["kind"] in ("ConstantExpr", "IntegerLiteral",
                                                "CharacterLiteral", "UnaryOperator"):
            try:
                return int(node["value"])
            except (TypeError, ValueError):
                pass
        if node["kind"] == "DeclRefExpr" and enums is not None:
            ref = node.get("referencedDecl", {})
            if ref.get("kind") == "EnumConstantDecl" and ref.get("id") in enums:
                return enums[ref["id"]]
        if node["kind"] == "UnaryOperator" and node.get("opcode") == "-":
            return -const_int(node["inner"][0], enums)
        if node["kind"] == "BinaryOperator" and node.get("opcode") == "+":
            return const_int(node["inner"][0], enums) + const_int(node["inner"][1], enums)
        if node["kind"] == "BinaryOperator" and node.get("opcode") == "*":
            return const_int(node["inner"][0], enums) * const_int(node["inner"][1], enums)
        for v in node.get("inner", []) or []:
            try:
                return const_int(v, enums)
            except Unsupported:
                pass
    raise Unsupported("cannot evaluate case label")


class Unsupported(Exception):
    pass


def die(msg, node=None):
    loc = ""
    if node is not None:
        r = node.get("range", {}).get("begin", {})
        loc = f" (line {r.get('line', '?')})"
    raise Unsupported(msg + loc)


def ctype(node_or_type):
    t = node_or_type.get("type", node_or_type) if isinstance(node_or_type, dict) else node_or_type
    return t.get("desugaredQualType", t.get("qualType"))


def strip_quals(t):
    """Removes cv-qualifiers (`const`/`volatile`), including pointer-level
    ones such as `char *const`, and normalises spacing."""
    t = re.sub(r"\b(const|volatile|restrict|__restrict)\b", " ", t)
    t = re.sub(r"\s*\*\s*", "*", t)
    return re.sub(r"\s+", " ", t).strip()


class Ctx:
    def __init__(self, enums, layout):
        self.enums = enums
        self.layout = layout
        self.literals = []          # list of bytes strings
        self.literal_offsets = {}   # bytes -> offset

    def literal(self, data):
        if data not in self.literal_offsets:
            self.literal_offsets[data] = sum(len(x) + 1 for x in self.literals)
            self.literals.append(data)
        return self.literal_offsets[data]

    def literal_bytes(self):
        out = []
        for x in self.literals:
            out.extend(x)
            out.append(0)
        return out


def int_ty(t, node=None, enums=None):
    t = strip_quals(t)
    if t in INT_TYPES:
        w, s = INT_TYPES[t]
        return w, s
    if t.startswith("enum ") or t.startswith("tg3_error_code"):
        return 32, False  # every enum used here has only non-negative values
    die(f"unsupported integer type '{t}'", node)


def lean_intty(w, s):
    return f"⟨{w}, {'true' if s else 'false'}⟩"


RECORDS = set()


def is_ptr(t):
    return strip_quals(t).endswith("*")


def is_struct(t):
    """True for struct/union types (not pointers to them)."""
    t = strip_quals(t)
    if t.endswith("*"):
        return False
    if t.startswith("struct ") or t.startswith("union "):
        return True
    return t in RECORDS


def is_array(t):
    """True for C array types `T[N]` (not decayed pointers)."""
    t = strip_quals(t)
    return t.endswith("]") and "[" in t


def scalar_ty(t, node=None):
    t = strip_quals(t)
    if t == "double":
        return ".f64"
    if t.endswith("*"):
        return ".ptr"
    if "(*)(" in t:
        return ".ptr"  # function pointer: may be loaded and tested, never called
    w, s = int_ty(t, node)
    return f"(.int {lean_intty(w, s)})"


class FnTranslator:
    def __init__(self, ctx, fn, fids, stack_fns=frozenset()):
        self.ctx = ctx
        self.fn = fn
        self.fids = fids
        self.stack_fns = frozenset(stack_fns)
        self.vars = {}  # decl name+id -> int
        self.names = []
        self.loops = []  # hoisted loop statements (name, lean term)

    def var_id(self, decl):
        key = decl.get("id") or decl["name"]
        if key not in self.vars:
            self.vars[key] = len(self.vars)
            self.names.append(decl["name"])
        return self.vars[key]

    def ref_var(self, ref, node):
        # referencedDecl has the declaration id; match by id
        key = ref.get("id")
        if key in self.vars:
            return self.vars[key]
        die(f"reference to unknown local '{ref.get('name')}'", node)

    # ---- lvalues -------------------------------------------------------
    def lvalue(self, n):
        k = n["kind"]
        if k == "ParenExpr":
            return self.lvalue(n["inner"][0])
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] in ("VarDecl", "ParmVarDecl"):
                if is_struct(ctype(n)) or (ref["kind"] == "VarDecl" and is_array(ctype(n))):
                    # lowered to a pointer to the object block (bound by a
                    # caller parameter or by a local `.stack` allocation)
                    return ("mem", f"(.var {self.ref_var(ref, n)})", ctype(n))
                return ("var", self.ref_var(ref, n))
            die(f"unsupported lvalue ref kind {ref['kind']}", n)
        if k == "MemberExpr":
            base = n["inner"][0]
            if base["kind"] == "MemberExpr" and not base.get("name"):
                # member of an anonymous struct/union: C11 6.7.2.1p13 makes it
                # a member of the enclosing record, so measure it there
                n = dict(base, name=n["name"], type=n["type"])
                base = n["inner"][0]
            off = self.member_offset(n)
            if n["isArrow"]:
                return ("mem", f"(.field {self.rvalue(base)} {off})", ctype(n))
            lv = self.lvalue(base)
            if lv[0] != "mem":
                die("member of non-memory struct", n)
            return ("mem", f"(.field {lv[1]} {off})", ctype(n))
        if k == "StringLiteral":
            # `"data:"[i]` / decayed literal used as an lvalue: address it
            return ("mem", self.string_literal(n), ctype(n))
        if k == "ArraySubscriptExpr":
            base, idx = n["inner"]
            elem = self.ctx.layout.sizeof(ctype(n), n)
            return ("mem", f"(.index {self.rvalue(base)} {self.rvalue(idx)} {elem})", ctype(n))
        if k == "UnaryOperator" and n["opcode"] == "*":
            return ("mem", self.rvalue(n["inner"][0]), ctype(n))
        die(f"unsupported lvalue {k}", n)

    def member_offset(self, n):
        base = n["inner"][0]
        bt = strip_quals(ctype(base))
        if n["isArrow"]:
            if not bt.endswith("*"):
                die("arrow on non-pointer", n)
            bt = strip_quals(bt[:-1])
        elif bt.startswith("union"):
            # Every member of a union starts at offset 0.  Anonymous union
            # type spellings from clang cannot be named in offsetof probes.
            return 0
        return self.ctx.layout.offsetof(bt, n["name"], n)

    # ---- rvalues -------------------------------------------------------
    def rvalue(self, n):
        k = n["kind"]
        if k == "ParenExpr":
            return self.rvalue(n["inner"][0])
        if k == "IntegerLiteral" or k == "CharacterLiteral":
            w, s = int_ty(ctype(n), n)
            v = int(n["value"]) % (1 << w)
            return f"(.const (.int {lean_intty(w, s)} {v}))"
        if k == "FloatingLiteral":
            if strip_quals(ctype(n)) != "double":
                die("non-double float literal", n)
            bits = struct.unpack("<Q", struct.pack("<d", float(n["value"])))[0]
            return f"(.const (.f64 {bits}))"
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] == "EnumConstantDecl":
                v = self.ctx.enums[ref["id"]]
                w, s = int_ty(ctype(n), n)
                return f"(.const (.int {lean_intty(w, s)} {v % (1 << w)}))"
            die("DeclRefExpr used as rvalue without LValueToRValue", n)
        if k in ("ImplicitCastExpr", "CStyleCastExpr"):
            ck = n["castKind"]
            inner = n["inner"][0]
            if ck == "LValueToRValue":
                lv = self.lvalue(inner)
                if lv[0] == "var":
                    return f"(.var {lv[1]})"
                return f"(.load {scalar_ty(lv[2], n)} {lv[1]})"
            if ck == "IntegralCast":
                w, s = int_ty(ctype(n), n)
                return f"(.cast {lean_intty(w, s)} {self.rvalue(inner)})"
            if ck == "IntegralToFloating":
                if strip_quals(ctype(n)) != "double":
                    die("integer conversion to a non-double type", n)
                int_ty(ctype(inner), inner)  # reject anything but integers
                return f"(.f64OfInt {self.rvalue(inner)})"
            if ck == "FloatingToIntegral":
                if strip_quals(ctype(inner)) != "double":
                    die("conversion from a non-double type", n)
                if strip_quals(ctype(n)) == "_Bool":
                    die("conversion to _Bool", n)
                w, s = int_ty(ctype(n), n)
                return f"(.f64ToInt {lean_intty(w, s)} {self.rvalue(inner)})"
            if ck in ("NoOp", "BitCast"):
                return self.rvalue(inner)
            if ck == "NullToPointer":
                return "(.const .null)"
            if ck == "ArrayToPointerDecay":
                if inner["kind"] == "StringLiteral":
                    return self.string_literal(inner)
                lv = self.lvalue(inner)
                if lv[0] != "mem":
                    die("decay of non-memory array", n)
                return lv[1]
            if ck == "FunctionToPointerDecay":
                die("function pointer", n)
            die(f"unsupported cast {ck}", n)
        if k == "UnaryExprOrTypeTraitExpr" and n.get("name") == "sizeof":
            if "argType" in n:
                tt = n["argType"].get("desugaredQualType", n["argType"].get("qualType"))
            else:
                tt = ctype(n["inner"][0])
            sz = self.ctx.layout.sizeof(tt, n)
            w, sgn = int_ty(ctype(n), n)
            v = sz if isinstance(sz, str) else sz % (1 << w)
            return f"(.const (.int {lean_intty(w, sgn)} {v}))"
        if k == "BinaryOperator":
            op = n["opcode"]
            a, b = n["inner"]
            if op == "&&":
                return f"(.land {self.rvalue(a)} {self.rvalue(b)})"
            if op == "||":
                return f"(.lor {self.rvalue(a)} {self.rvalue(b)})"
            ops = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod",
                   "<<": "shl", ">>": "shr", "&": "band", "|": "bor", "^": "bxor",
                   "<": "lt", "<=": "le", ">": "gt", ">=": "ge", "==": "eq", "!=": "ne"}
            if op not in ops:
                die(f"unsupported binary operator {op} in expression", n)
            if op in ("<", "<=", ">", ">=", "==", "!="):
                ot = strip_quals(ctype(a))
                if is_ptr(ot):
                    t = "none"
                else:
                    t = "none" if ot == "double" else f"(some {lean_intty(*int_ty(ot, n))})"
            elif op == "-" and is_ptr(strip_quals(ctype(a))) and is_ptr(strip_quals(ctype(b))):
                # pointer difference: MiniC offsets are bytes, so only for
                # byte-sized pointees
                for side in (a, b):
                    pt = strip_quals(strip_quals(ctype(side))[:-1].strip())
                    if pt not in ("char", "unsigned char", "signed char", "uint8_t", "int8_t"):
                        die(f"pointer difference on {pt} *", n)
                t = "none"
            else:
                rt = strip_quals(ctype(n))
                if is_ptr(rt):
                    die("pointer arithmetic via +/-; use subscripts", n)
                t = f"(some {lean_intty(*int_ty(rt, n))})"
            return f"(.bin .{ops[op]} {t} {self.rvalue(a)} {self.rvalue(b)})"
        if k == "UnaryOperator":
            op = n["opcode"]
            a = n["inner"][0]
            if op == "!":
                return f"(.un .lnot {lean_intty(32, True)} {self.rvalue(a)})"
            if op == "-":
                return f"(.un .neg {lean_intty(*int_ty(ctype(n), n))} {self.rvalue(a)})"
            if op == "~":
                return f"(.un .bnot {lean_intty(*int_ty(ctype(n), n))} {self.rvalue(a)})"
            if op == "&":
                lv = self.lvalue(a)
                if lv[0] != "mem":
                    die("address of a local", n)
                return lv[1]
            die(f"unsupported unary operator {op} in expression", n)
        if k == "ConditionalOperator":
            c, a, b = n["inner"]
            return f"(.cond {self.rvalue(c)} {self.rvalue(a)} {self.rvalue(b)})"
        if k == "CallExpr":
            builtin = self.builtin_call(n)
            if builtin is not None:
                return builtin
            fid, args = self.call_parts(n)
            if fid in self.stack_fns:
                die("call to a stack-using function inside an expression", n)
            return f"(.call {fid} [{', '.join(args)}])"
        if k in ("MemberExpr", "ArraySubscriptExpr"):
            lv = self.lvalue(n)
            if lv[0] != "mem":
                die(f"{k} of a non-memory object", n)
            if is_struct(lv[2]):
                die("struct value used in an expression", n)
            return f"(.load {scalar_ty(lv[2], n)} {lv[1]})"
        if k == "StringLiteral":
            die("string literal used as a value", n)
        die(f"unsupported expression {k}", n)

    def string_literal(self, n):
        """Emit a pointer to the literal's bytes in the literal block.

        clang's `-ast-dump=json` spells `value` with the surrounding quotes
        and escapes still present, so they must be stripped/decoded here:
        otherwise every C string literal in MiniC would carry two extra '"'
        bytes and every strcmp against it would be wrong."""
        raw = n["value"]
        if len(raw) < 2 or raw[0] != '"' or raw[-1] != '"':
            die(f"unexpected string literal spelling {raw!r}", n)
        body = raw[1:-1]
        out = bytearray()
        i = 0
        while i < len(body):
            ch = body[i]
            if ch != "\\":
                out.extend(ch.encode("utf-8"))
                i += 1
                continue
            i += 1
            if i >= len(body):
                die(f"truncated escape in literal {raw!r}", n)
            esc = body[i]
            simple = {"n": 10, "t": 9, "r": 13, "0": 0, "\\": 92, '"': 34, "'": 39,
                      "a": 7, "b": 8, "f": 12, "v": 11, "?": 63}
            if esc in simple:
                out.append(simple[esc])
                i += 1
            elif esc == "x":
                j = i + 1
                while j < len(body) and body[j] in "0123456789abcdefABCDEF":
                    j += 1
                if j == i + 1:
                    die(f"bad \\x escape in literal {raw!r}", n)
                out.append(int(body[i + 1:j], 16) & 0xFF)
                i = j
            else:
                die(f"unsupported escape \\{esc} in literal {raw!r}", n)
        data = bytes(out)
        off = self.ctx.literal(data)
        return f"(.const (.ptr {LIT_BLOCK} {off}))"

    def builtin_call(self, n):
        """Maps the C library calls the verified core uses onto MiniC forms."""
        callee = n["inner"][0]
        while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            callee = callee["inner"][0]
        if callee["kind"] != "DeclRefExpr":
            return None
        name = callee["referencedDecl"].get("name")
        if name in ("tg3__serialize_str", "tg3__serialize_req_str"):  # call_parts handles the struct argument
            return None
        args = [self.rvalue(x) for x in n["inner"][1:]]
        if name in ("memcmp", "__builtin_memcmp", "tg3__memcmp"):
            if len(args) != 3:
                die("memcmp arity", n)
            return f"(.memcmp {args[0]} {args[1]} {args[2]})"
        if name in ("strlen", "__builtin_strlen", "tg3__strlen"):
            if len(args) != 1:
                die("strlen arity", n)
            return f"(.strlen {args[0]})"
        if name == "tg3json__double_from_bits":
            if len(args) != 1:
                die("double_from_bits arity", n)
            return f"(.f64FromBits {args[0]})"
        if name == "tg3json__double_bits":
            if len(args) != 1:
                die("double_bits arity", n)
            return f"(.f64ToBits {args[0]})"
        return None

    def alloc_callback(self, n):
        """`X->alloc.alloc(size, ud)` / `X->alloc.free(ptr, size, ud)` on a
        `tg3_arena *X`: the user allocator callbacks, modelled by the MiniC
        allocator primitives (`.alloc` / `.free`).  `user_data` is only
        passed through to the callback, so it is not evaluated.  Returns
        (kind, args) or None."""
        callee = n["inner"][0]
        while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            callee = callee["inner"][0]
        if callee["kind"] == "DeclRefExpr":
            # the JSON lexer's allocator boundary (tinygltf_json_c.h)
            name = callee["referencedDecl"].get("name")
            if name not in JSON_ALLOC:
                return None
            args = [self.rvalue(x) for x in n["inner"][1:]]
            kind = JSON_ALLOC[name]
            want = 1 if kind in ("alloc", "freeAny") else 2
            if len(args) != want:
                die(f"{name} arity", n)
            return kind, args
        if callee["kind"] != "MemberExpr" or callee.get("name") not in ("alloc", "free"):
            return None
        base = callee["inner"][0]
        while base["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            base = base["inner"][0]
        if (base["kind"] == "DeclRefExpr" and callee.get("isArrow")
                and strip_quals(ctype(base)) == "tg3_allocator*"):
            # `alloc->alloc(size, ud)`: the same callbacks, before they are
            # copied into the arena that is being allocated
            pass
        elif base["kind"] != "MemberExpr" or base.get("name") != "alloc" or not base.get("isArrow"):
            die("call through a function pointer other than arena->alloc", n)
        elif "tg3_arena" not in ctype(base["inner"][0]):
            die("allocator callback on a non-arena object", n)
        args = [self.rvalue(x) for x in n["inner"][1:]]
        kind = callee["name"]
        if kind == "alloc" and len(args) != 2:
            die("alloc callback arity", n)
        if kind == "free" and len(args) != 3:
            die("free callback arity", n)
        return kind, args[:-1]

    def ext_callback(self, n):
        """`X->fs.read_file(...)`, `X->fs.free_file(...)` and
        `cbs->on_...(...)`: the callbacks with a contract in MiniC
        (`extStep`).  The function pointer is passed as the first argument,
        so that a null one is UB.  `user_data`, and the index of a stream
        element, are only passed through, so they are left out.
        Returns (kind, args) or None."""
        callee = n["inner"][0]
        while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            callee = callee["inner"][0]
        if callee["kind"] != "MemberExpr":
            return None
        name = callee.get("name")
        base = callee["inner"][0]
        while base["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            base = base["inner"][0]
        bt = strip_quals(ctype(base)).rstrip("*").replace("struct ", "")
        params = n["inner"][1:]
        if bt == "tg3_fs_callbacks" and name in ("read_file", "free_file"):
            kind, want, used = (("readFile", 5, 4) if name == "read_file" else ("freeFile", 3, 2))
        elif bt == "tg3_stream_callbacks" and name.startswith("on_"):
            elem = params[0]
            while elem["kind"] in ("ImplicitCastExpr", "ParenExpr"):
                elem = elem["inner"][0]
            t = strip_quals(ctype(elem))
            if not is_ptr(t) or not is_struct(t[:-1].strip()):
                die("stream callback without an element", n)
            kind = f"(.stream {self.ctx.layout.sizeof(t[:-1].strip(), n)})"
            want, used = (2, 1) if name == "on_asset" else (3, 1)
        else:
            return None
        if len(params) != want:
            die(f"{name} callback arity", n)
        kind = kind if kind[0] == "(" else f".{kind}"
        return kind, [self.rvalue(callee_load(n["inner"][0]))] + [self.rvalue(x) for x in params[:used]]

    def sink_call(self, n):
        callee = n["inner"][0]
        while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            callee = callee["inner"][0]
        if callee["kind"] != "DeclRefExpr":
            return None
        if callee["referencedDecl"].get("name") in ("memcpy", "__builtin_memcpy", "tg3__memcpy"):
            args = [self.rvalue(x) for x in n["inner"][1:]]
            if len(args) != 3:
                die("memcpy arity", n)
            return f"(.memcpy {args[0]} {args[1]} {args[2]})"
        if callee["referencedDecl"].get("name") not in SINKS:
            return None
        args = [self.rvalue(x) for x in n["inner"][1:]]
        return f"(.sink [{', '.join(args)}])"

    def call_parts(self, n):
        callee = n["inner"][0]
        while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
            callee = callee["inner"][0]
        if callee["kind"] != "DeclRefExpr" or callee["referencedDecl"]["kind"] != "FunctionDecl":
            die("indirect call", n)
        name = callee["referencedDecl"]["name"]
        if name in EXTERNAL:
            return EXTERNAL[name], [self.rvalue(x) for x in n["inner"][1:]]
        if name not in self.fids:
            die(f"call to untranslated function {name}", n)
        args = n["inner"][1:]
        # Functions 310 and 311 read both fields of the by-value tg3_str before
        # any write. The MiniC parameter denotes the input field's address.
        # Keep this lowering specific to this read-only use.
        if name in ("tg3__serialize_str", "tg3__serialize_req_str"):
            value = args[2]
            if (value["kind"] != "ImplicitCastExpr" or value["castKind"] != "LValueToRValue"
                    or strip_quals(ctype(value)) != "struct tg3_str"
                    or value["inner"][0]["kind"] != "MemberExpr"):
                die(f"expected a tg3_str member for {name}", value)
            field = self.lvalue(value["inner"][0])
            return self.fids[name], [self.rvalue(args[0]), self.rvalue(args[1]), field[1]]
        return self.fids[name], [self.rvalue(x) for x in args]

    # ---- statements ----------------------------------------------------
    def assign(self, lv, rhs_lean, n):
        if lv[0] == "var":
            return f"(.set {lv[0+1]} {rhs_lean})"
        return f"(.store {scalar_ty(lv[2], n)} {lv[1]} {rhs_lean})"

    def stmt(self, n):
        if not n:
            return ".skip"
        k = n["kind"]
        if k == "CompoundStmt":
            return self.seq([self.stmt(x) for x in n.get("inner", [])])
        if k == "NullStmt":
            return ".skip"
        if k == "DeclStmt":
            out = []
            for d in n["inner"]:
                if d["kind"] != "VarDecl":
                    die("unsupported declaration", d)
                if d.get("storageClass") == "static":
                    die("static local", d)
                vid = self.var_id(d)
                if "inner" in d:
                    out.append(f"(.set {vid} {self.rvalue(d['inner'][0])})")
                elif is_struct(ctype(d)) or is_array(ctype(d)):
                    # Local struct/array storage: a fresh scratch block outside
                    # the heap allocator's id space (`ExtCall.stack`). Function
                    # locals live for the dynamic extent of the call; proofs
                    # only pass pointers to them down, never heap-escaping.
                    sz = self.ctx.layout.sizeof(ctype(d), d)
                    out.append(f"(.ext (.stack {sz}) (some {vid}) [])")
            return self.seq(out)
        if k == "ReturnStmt":
            if "inner" in n:
                return f"(.ret (some {self.rvalue(n['inner'][0])}))"
            return "(.ret none)"
        if k == "BreakStmt":
            return ".brk"
        if k == "ContinueStmt":
            return ".cont"
        if k == "IfStmt":
            inner = n["inner"]
            c = self.rvalue(inner[0])
            a = self.stmt(inner[1])
            b = self.stmt(inner[2]) if n.get("hasElse") else ".skip"
            return f"(.ite {c} {a} {b})"
        if k == "DoStmt":
            # only the macro idiom `do { ... } while (0)`: one pass over the body
            body, cond = n["inner"]
            while cond["kind"] in ("ImplicitCastExpr", "ParenExpr"):
                cond = cond["inner"][0]
            if cond["kind"] != "IntegerLiteral" or int(cond["value"]) != 0:
                die("do-while loop other than do { ... } while (0)", n)
            if exits_enclosing(body):
                die("break/continue inside do { ... } while (0)", n)
            return self.stmt(body)
        if k == "WhileStmt":
            c, body = n["inner"]
            return self.hoist(f"(.loop (.ite {self.rvalue(c)} {self.stmt(body)} .brk) .skip)")
        if k == "ForStmt":
            init, condvar, cond, inc, body = n["inner"]
            if condvar:
                die("for with condition variable", n)
            c = self.rvalue(cond) if cond else "(.const (.int ⟨32, true⟩ 1))"
            return self.seq([self.stmt(init) if init else ".skip",
                             self.hoist(f"(.loop (.ite {c} {self.stmt(body)} .brk) {self.stmt(inc) if inc else '.skip'})")])
        if k == "SwitchStmt":
            return self.switch(n)
        if k == "BinaryOperator" and n["opcode"] == "=":
            lhs, rhs = n["inner"]
            lv = self.lvalue(lhs)
            r = rhs
            while r["kind"] == "ParenExpr" or (r["kind"] == "ImplicitCastExpr" and r["castKind"] == "NoOp"):
                r = r["inner"][0]
            rr = r
            while rr["kind"] in ("ParenExpr", "ImplicitCastExpr", "CStyleCastExpr"):
                rr = rr["inner"][0]
            if rr["kind"] == "CallExpr" and lv[0] == "var":
                callee = rr["inner"][0]
                while callee["kind"] in ("ImplicitCastExpr", "ParenExpr"):
                    callee = callee["inner"][0]
                cname = (callee["referencedDecl"].get("name")
                         if callee["kind"] == "DeclRefExpr" else None)
                cb = self.alloc_callback(rr)
                if cb is not None:
                    if cb[0] != "alloc":
                        die("free callback has no result", rr)
                    return f"(.alloc (some {lv[1]}) {cb[1][0]})"
                xc = self.ext_callback(rr)
                if xc is not None:
                    if r is not rr:
                        die("callback result converted", rr)
                    return f"(.ext {xc[0]} (some {lv[1]}) [{', '.join(xc[1])}])"
            if r["kind"] == "CallExpr":
                bc = self.builtin_call(r)
                if bc is not None:
                    return self.assign(lv, bc, n)
            if lv[0] == "var" and rr["kind"] == "CallExpr" and (
                    (r is rr and ctype(r) == ctype(lhs))
                    or (is_ptr(ctype(rr)) and is_ptr(ctype(lhs)))):
                # pointer-to-pointer casts are no-ops on MiniC pointers, so
                # `p = (T *)f(...)` is still a statement-level call
                fid, args = self.call_parts(rr)
                kind = "callS" if fid in self.stack_fns else "call"
                return f"(.{kind} (some {lv[1]}) {fid} [{', '.join(args)}])"
            return self.assign(lv, self.rvalue(rhs), n)
        if k == "CompoundAssignOperator":
            lhs, rhs = n["inner"]
            lv = self.lvalue(lhs)
            ops = {"+=": "add", "-=": "sub", "*=": "mul", "|=": "bor", "&=": "band",
                   "^=": "bxor", "<<=": "shl", ">>=": "shr"}
            op = ops.get(n["opcode"]) or die(f"unsupported {n['opcode']}", n)
            ct = int_ty(ctype(n["computeResultType"]), n)
            lt = int_ty(ctype(lhs), n)
            cur = f"(.var {lv[1]})" if lv[0] == "var" else f"(.load {scalar_ty(lv[2], n)} {lv[1]})"
            rhs_c = self.rvalue(rhs) if op in ("shl", "shr") else f"(.cast {lean_intty(*ct)} {self.rvalue(rhs)})"
            val = f"(.cast {lean_intty(*lt)} (.bin .{op} (some {lean_intty(*ct)}) (.cast {lean_intty(*ct)} {cur}) {rhs_c}))"
            return self.assign(lv, val, n)
        if k == "UnaryOperator" and n["opcode"] in ("++", "--"):
            nt = strip_quals(ctype(n))
            if is_ptr(nt):
                if n["opcode"] != "++":
                    die("pointer decrement", n)
                lv = self.lvalue(n["inner"][0])
                cur = f"(.var {lv[1]})" if lv[0] == "var" else f"(.load .ptr {lv[1]})"
                return self.assign(lv, f"(.field {cur} 1)", n)
            lv = self.lvalue(n["inner"][0])
            w, s = int_ty(ctype(n), n)
            # integer promotion: types narrower than int are promoted to int
            pw, ps = (32, True) if w < 32 else (w, s)
            cur = f"(.var {lv[1]})" if lv[0] == "var" else f"(.load {scalar_ty(lv[2], n)} {lv[1]})"
            op = "add" if n["opcode"] == "++" else "sub"
            val = (f"(.cast {lean_intty(w, s)} (.bin .{op} (some {lean_intty(pw, ps)}) "
                   f"(.cast {lean_intty(pw, ps)} {cur}) (.const (.int {lean_intty(pw, ps)} 1))))")
            return self.assign(lv, val, n)
        if k == "CallExpr":
            sink = self.sink_call(n)
            if sink is not None:
                return sink
            cb = self.alloc_callback(n)
            if cb is not None:
                if cb[0] == "free":
                    return f"(.free {cb[1][0]} {cb[1][1]})"
                if cb[0] == "freeAny":
                    return f"(.freeAny {cb[1][0]})"
                die("alloc callback result discarded", n)
            xc = self.ext_callback(n)
            if xc is not None:
                return f"(.ext {xc[0]} none [{', '.join(xc[1])}])"
            fid, args = self.call_parts(n)
            kind = "callS" if fid in self.stack_fns else "call"
            return f"(.{kind} none {fid} [{', '.join(args)}])"
        if k in ("CStyleCastExpr",) and n["castKind"] == "ToVoid":
            inner = n["inner"][0]
            while inner["kind"] in ("ParenExpr",):
                inner = inner["inner"][0]
            if inner["kind"] == "CallExpr":
                return self.stmt(inner)
            if inner["kind"] == "ImplicitCastExpr" and inner["castKind"] == "LValueToRValue":
                inner = inner["inner"][0]
            if (inner["kind"] == "DeclRefExpr"
                    and inner["referencedDecl"]["kind"] == "ParmVarDecl"):
                return ".skip"  # `(void)param;`: parameters are always initialised
            die("(void) cast of a non-call expression", n)
        die(f"unsupported statement {k}", n)

    def hoist(self, term):
        """Loops become named definitions so proofs can treat them opaquely."""
        name = f"{self.fn['name']}_loop{len(self.loops)}"
        self.loops.append((name, term))
        return name

    @staticmethod
    def terminates(node):
        """True if control never falls out of `node` (last statement returns
        or breaks)."""
        while node is not None:
            k = node["kind"]
            if k in ("ReturnStmt", "BreakStmt"):
                return True
            if k == "CompoundStmt":
                inner = node.get("inner") or []
                node = inner[-1] if inner else None
                continue
            return False
        return False

    def switch(self, n):
        """`switch` with grouped case labels; supports fallthrough and
        `default`. Every case must terminate (return/break) or fall through.
        Case bodies may span sibling statements in the switch's block; a
        `break` binding to this switch is supported as a top-level statement
        of the case group (terminating that group)."""
        if "cond" in n:
            cond, body = n["cond"], n["body"]
        else:
            cond, body = n["inner"][0], n["inner"][1]
        sel = self.rvalue(cond)
        st = lean_intty(*int_ty(ctype(cond), n))

        def has_switch_break(node):
            if not isinstance(node, dict):
                return False
            k = node.get("kind")
            if k == "BreakStmt":
                return True
            if k in ("ForStmt", "WhileStmt", "DoStmt", "SwitchStmt"):
                return False
            return any(has_switch_break(x) for x in (node.get("inner") or []))

        def absorb(node):
            labels = []
            while True:
                subs = node.get("inner", [])
                if node["kind"] == "DefaultStmt":
                    labels.append(None)
                    rest = subs
                else:
                    if not subs:
                        die("case label without value", node)
                    labels.append(const_int(subs[0], self.ctx.enums))
                    rest = subs[1:]
                if (len(rest) == 1 and rest[0]["kind"] in ("CaseStmt", "DefaultStmt")):
                    node = rest[0]
                    continue
                return labels, list(rest)

        raw = []
        cur_labels, cur_stmts = None, []
        for c in body.get("inner", []):
            if c["kind"] in ("CaseStmt", "DefaultStmt"):
                if cur_labels is not None:
                    raw.append((cur_labels, cur_stmts))
                cur_labels, first_stmts = absorb(c)
                cur_stmts = first_stmts
            else:
                if cur_labels is None:
                    die(f"unexpected {c['kind']} inside switch", c)
                cur_stmts.append(c)
        if cur_labels is not None:
            raw.append((cur_labels, cur_stmts))

        groups = []  # (label or None, [statements])
        for labels, stmts in raw:
            clean = []
            for idx, stx in enumerate(stmts):
                if stx["kind"] == "BreakStmt":
                    clean.append(stx)
                    break  # statements after an unconditional break are dead
                if has_switch_break(stx):
                    die("break inside switch case other than final statement", stx)
                clean.append(stx)
            for lab in labels:
                groups.append((lab, clean))
        if not groups:
            return ".skip"
        bodies = []
        for _, stmts in groups:
            leans = []
            for stx in stmts:
                leans.append(".skip" if stx["kind"] == "BreakStmt" else self.stmt(stx))
            bodies.append(self.seq(leans or [".skip"]))
        fall = [None] * len(groups)
        nxt = ".skip"
        for idx in range(len(groups) - 1, -1, -1):
            _, stmts = groups[idx]
            term = bool(stmts) and (self.terminates(stmts[-1]) or stmts[-1]["kind"] == "BreakStmt")
            fall[idx] = bodies[idx] if term else self.seq([bodies[idx], nxt])
            nxt = fall[idx]
        default = ".skip"
        for idx, (label, _) in enumerate(groups):
            if label is None:
                default = fall[idx]
        chain = default
        for idx in range(len(groups) - 1, -1, -1):
            label, _ = groups[idx]
            if label is None:
                continue
            chain = (f"(.ite (.bin .eq (some {st}) {sel} (.const (.int {st} {label}))) "
                     f"{fall[idx]} {chain})")
        return chain

    def seq(self, items):
        items = [x for x in items if x != ".skip"]
        if not items:
            return ".skip"
        out = items[-1]
        for x in reversed(items[:-1]):
            out = f"(.seq {x} {out})"
        return out

    def translate(self):
        params = [x for x in self.fn["inner"] if x["kind"] == "ParmVarDecl"]
        pids = [self.var_id(p) for p in params]
        body = [x for x in self.fn["inner"] if x["kind"] == "CompoundStmt"][0]
        b = self.stmt(body)
        return pids, b


def callee_load(n):
    """The callee of an indirect call, as the load of a function pointer."""
    while n["kind"] == "ParenExpr":
        n = n["inner"][0]
    if n["kind"] != "ImplicitCastExpr" or n["castKind"] != "LValueToRValue":
        die("callee is not a function pointer member", n)
    return n


class Layout:
    """Field offsets and sizes, measured with the real compiler."""

    def __init__(self):
        self.queries = {}
        self.results = None

    def _q(self, expr):
        if self.results is not None:
            if expr not in self.results:
                die(f"layout query {expr} missing after probing")
            return self.results[expr]
        self.queries[expr] = None
        return f"@@{expr}@@"

    def offsetof(self, rec, field, node=None):
        return self._q(f"offsetof({rec}, {field})")

    def sizeof(self, t, node=None):
        return self._q(f"sizeof({t})")

    def probe(self):
        with tempfile.TemporaryDirectory() as d:
            c = os.path.join(d, "probe.c")
            exe = os.path.join(d, "probe")
            with open(c, "w") as f:
                f.write(f'#include "{SRC}"\n#include <stddef.h>\n#include <stdio.h>\n')
                f.write("int main(void) {\n")
                for q in self.queries:
                    f.write(f'    printf("%zu\\n", (size_t){q});\n')
                f.write("    return 0;\n}\n")
            subprocess.check_call([CLANG, f"--target={TARGET}", "-std=c11", "-w",
                                   f"-I{ROOT}", "-o", exe, c])
            vals = subprocess.check_output([exe]).decode().split()
        self.results = dict(zip(self.queries, (int(v) for v in vals)))


def exits_enclosing(n):
    """Does `n` contain a break/continue that binds to a statement around it?"""
    if not isinstance(n, dict):
        return False
    k = n.get("kind")
    if k in ("BreakStmt", "ContinueStmt"):
        return True
    if k in ("ForStmt", "WhileStmt", "DoStmt"):
        return False
    # a switch binds `break` but not `continue`; reject both to stay simple
    return any(exits_enclosing(x) for x in n.get("inner", []))


def load_ast():
    out = subprocess.check_output(
        [CLANG, "-Xclang", "-ast-dump=json", "-fsyntax-only", "-std=c11",
         f"--target={TARGET}", f"-I{ROOT}", SRC], stderr=subprocess.DEVNULL)
    return json.loads(out)


def collect_enums(ast):
    enums = {}

    def walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "EnumConstantDecl":
                ce = n["inner"][0]
                enums[n["id"]] = int(ce["value"])
            for v in n.get("inner", []):
                walk(v)
    walk(ast)
    return enums


def collect_records(ast):
    """Names of struct/union types (tags and typedefs of records)."""
    def walk(n):
        if isinstance(n, dict):
            k = n.get("kind")
            if k in ("RecordDecl", "CXXRecordDecl") and n.get("name"):
                RECORDS.add(n["name"])
            if k == "TypedefDecl" and n.get("name"):
                inner = n.get("inner") or []
                t = inner[0].get("type", {}).get("qualType", "") if inner else ""
                if t.startswith("struct ") or t.startswith("union "):
                    RECORDS.add(n["name"])
                elif t in RECORDS:
                    RECORDS.add(n["name"])
            for v in n.get("inner", []):
                walk(v)
    walk(ast)


def stack_using_fns(out):
    """Functions that allocate local stack blocks, directly or transitively."""
    texts = [" ".join([body] + [t for _, t in loops]) for _, _, body, _, loops in out]
    direct = re.compile(r"\(\.ext \(\.stack ")
    call_any = re.compile(r"\(\.(?:call|callS) (?:none |\(some \d+\) )?(\d+) \[")
    stack = {i for i, t in enumerate(texts) if direct.search(t)}
    # `tg3json__dtoa_c` (372) is called through `.callS`, so it cleans its
    # own stack blocks.  A function whose only stack-using callee is 372
    # therefore does not itself need the cleaning call form.
    while True:
        more = {i for i, t in enumerate(texts) if i not in stack
                and any(int(c) in stack and int(c) != 372 for c in call_any.findall(t))}
        if not more:
            break
        stack |= more
    return stack


def check_expr_calls(out):
    """Expression-level calls run read-only in MiniC (a write is UB there), so
    a call to a function that writes, allocates or frees must be a statement
    `f(...);` or `local = f(...);`. Reject anything else instead of emitting a
    term that is always UB."""
    texts = [" ".join([body] + [t for _, t in loops]) for _, _, body, _, loops in out]
    write_op = re.compile(r"\(\.(?:store|alloc|free|freeAny|memcpy|sink|ext)\b")
    callee = re.compile(r"\(\.(?:call|callS) (?:none |\(some \d+\) )?(\d+) \[")
    expr_call = re.compile(r"\(\.call (\d+) \[")
    writers = {i for i, t in enumerate(texts) if write_op.search(t)}
    while True:
        more = {i for i, t in enumerate(texts) if i not in writers
                and any(int(c) in writers for c in callee.findall(t))}
        if not more:
            break
        writers |= more
    names = {i: o[0] for i, o in enumerate(out)}
    names.update({i: name for name, i in EXTERNAL.items()})
    writers |= set(EXTERNAL.values())
    for i, t in enumerate(texts):
        for c in expr_call.findall(t):
            if int(c) in writers:
                die(f"{out[i][0]}: call to {names[int(c)]}, which writes memory, "
                    "inside an expression; assign its result to a local first")


def generate():
    ast = load_ast()
    collect_records(ast)
    enums = collect_enums(ast)
    fns = {}
    for n in ast["inner"]:
        if n.get("kind") == "FunctionDecl" and n.get("name") in FUNCTIONS and "inner" in n:
            if any(x["kind"] == "CompoundStmt" for x in n["inner"]):
                fns[n["name"]] = n
    missing = [f for f in FUNCTIONS if f not in fns]
    if missing:
        die(f"functions not found: {missing}")
    fids = {name: i for i, name in enumerate(FUNCTIONS)}
    layout = Layout()
    ctx = Ctx(enums, layout)
    # First collect layout queries, probe, then emit with real numbers and the
    # transitive set of functions that own local stack blocks (calls to those
    # use the cleaning `.callS` form).
    stack_fns = set()
    for _ in range(6):
        out = []
        for name in FUNCTIONS:
            tr = FnTranslator(ctx, fns[name], fids, stack_fns)
            pids, body = tr.translate()
            out.append((name, pids, body, tr.names, tr.loops))
        if layout.results is None:
            layout.probe()
        new_stack = stack_using_fns(out)
        if layout.results is not None and new_stack == stack_fns:
            break
        stack_fns = new_stack
    else:
        die("stack-using call set did not converge")
    check_expr_calls(out)
    lines = [
        "/-",
        "  GENERATED by formal/tools/c2lean.py from tiny_gltf_v3.c — DO NOT EDIT.",
        f"  Target layout: {TARGET} (LP64, little-endian).",
        "-/",
        "import GlTF.C.Semantics",
        "",
        "namespace GlTF.C.Gen",
        "open GlTF.C",
        "set_option maxRecDepth 100000",
        "",
    ]
    for i, (name, pids, body, names, loops) in enumerate(out):
        for lname, lterm in loops:
            lines.append(f"/-- A loop of `{name}`. -/")
            lines.append(f"def {lname} : Stmt := {lterm}")
            lines.append("")
        lines.append(f"/-- `{name}` (function id {i}). Locals: "
                     + ", ".join(f"{j}={nm}" for j, nm in enumerate(names)) + " -/")
        lines.append(f"def fid_{name} : Nat := {i}")
        lines.append(f"def {name} : Func where")
        lines.append(f"  params := {pids}")
        lines.append(f"  body := {body}")
        lines.append("")
    lit = ctx.literal_bytes()
    lines.append("/-- String literals referenced by the translated functions. -/")
    lines.append("def literals : List UInt8 := " + repr(lit).replace("'", '"'))
    lines.append("")
    lines.append("def prog : Prog := fun f =>")
    lines.append("  match f with")
    for i, (name, _, _, _, _) in enumerate(out):
        lines.append(f"  | {i} => some {name}")
    lines.append("  | _ => none")
    lines.append("")
    lines.append("end GlTF.C.Gen")
    return "\n".join(lines) + "\n"


def main():
    try:
        text = generate()
    except Unsupported as e:
        print(f"c2lean: unsupported construct: {e}", file=sys.stderr)
        return 2
    if "--check" in sys.argv:
        with open(OUT) as f:
            if f.read() != text:
                print("c2lean: formal/GlTF/C/Gen.lean is stale; run formal/tools/c2lean.py",
                      file=sys.stderr)
                return 1
        return 0
    with open(OUT, "w") as f:
        f.write(text)
    print("wrote", OUT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
