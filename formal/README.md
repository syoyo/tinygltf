# tinygltf v3 — formal specification and verification (Lean 4)

This directory contains

1. a **Lean 4 specification** of what the tinygltf v3 C runtime must do
   (validation rules, GLB container framing),
2. **proofs about the specification** (e.g. a validated model can be indexed
   without going out of bounds),
3. **MiniC**, a small MIT-licensed operational semantics for the C subset used
   by the "verified core" of `tiny_gltf_v3.c`, a translator from the real C
   source into MiniC, and
4. **machine-checked proofs that the translated C code refines the
   specification** (no undefined behaviour, termination, functional
   correctness, frame).

Everything builds with `lake build`; there is no `sorry`, and every theorem
depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). No Mathlib, no `native_decide`, no `bv_decide`.

## Update log

- **2026-12-31** — Removed the obsolete checked-table compatibility module
  `T7DtoaTable` and the unused `RealOracle` / `RealOracleCovered` /
  `realCovered` definitions from `T7SerValue`. The serializer uses only the
  direct 372 formatter and `Dtoa.canonicalFmt`. The 5 giant generated writer
  documents passed direct C/spec comparison and their exact real-value lists
  passed reduced C/MiniC/spec comparisons; full-document MiniC runs remain
  interpreter-time limited as documented. Build and audit passed at 23,275
  theorems across 297 modules.

- **2026-12-31** — Direct DTOA integration completed. The translator now
  emits a stack-cleaning `.callS ... 372` for `tg3json__dtoa_c`, so the
  serializer invokes the verified total formatter instead of the external
  `.dtoa` token-table operation. `T7SerValue` proves the real branch against
  `Dtoa.call_correct` and `Dtoa.bitsToken`; `SerCtx` carries a
  `StackPrefix`, and the serializer stack requirements were updated from
  two to seven slots. `Printable` and the serializer/round-trip proofs no
  longer assume a token table or `RealOracle`; `NumberFit` was replaced by
  `IntFit` (now validating real bit fields as well). `T7RoundTrip` exposes
  `Matches.readCanonical` and `Matches.parsedCanonical` using
  `Dtoa.canonicalFmt_ok`. `CDiff` no longer injects a token table into
  serializer memory. Build and axiom audit passed (23,292 theorems across
  298 modules); translator check, all four C testers, focused differential
  suites, crafted direct-DTOA writer comparisons, and 717 generated writer cases, 260 direct serializer cases, and 36,260
  non-writer differential cases passed; the 5 largest generated writer
  models were checked C/spec directly and their exact real-value lists were
  checked C/MiniC/spec in reduced documents; the full-document MiniC runs
  remain interpreter-time limited.

- **2026-12-31** — Restored the public writer assembly. `T7WriteRefines`
  now defines `Matches` (invalid 80/none, failure 50/81, success 0 with the
  delivered block), `valFits`, the `Write.finite`/`valNonfinite` bridge
  (`finite_eq_valNonfinite`), and proves `PublicWrite.refines` from
  `write_json` and `write_glb`. `T7SerResult` and `T7SerTop` were brought
  in line with the 4,000,000,000 heap/stack guard and now publish the
  output block's stack bound and freshness. (Superseded by the direct-DTOA checkpoint above.) `T7RoundTrip` imports
  `(Historical; T7DtoaTable was later removed.) `T7DtoaTable` for the checked formatter, and `GlTF.lean` imports
  `T7DtoaTotal` so `check_axioms` covers all 298 modules. Build and axiom
  audit passed (23,211 theorems across 298 modules); all four C testers,
  translator check, `--members-only` (806 cases), `--stack-only` (194),
  and `--dtoa-only --n 200000` (226,780 + 56 probes) passed.

- **2026-12-30** — Added `Dtoa.canonicalFmt` / `Dtoa.canonicalFmt_ok`
  (`T7DtoaTotal.lean`): a deterministic, table-free formatter defined
  from the verified isolated `run_total` result, with `Write.FmtOk` for
  every finite `Binary64`. The serializer proof still models `dtoa_c`
  through the external `.dtoa` token-table step; direct serializer
  integration remains follow-up work. Build and axiom audit passed
  (23,183 theorems, 298 modules).

- **2026-12-30** — `Dtoa.call_correct` proves total correctness of
  translated function 372 for every binary64 bit pattern. Finite values
  round-trip through the specification parser, including negative zero.
  The theorem also covers nonfinite spellings, the returned pointer,
  the output bound and the frame after stack restoration. The build
  and audit passed for 23,176 theorems in 298 modules.

- **2026-12-30** — The writer proof now covers nonempty typed extension
  fields on materials, nodes, scenes and the model root. Model arrays
  preserve an existing raw member. Other typed fields replace its value.
  The proofs cover both branches and disposal after allocation failure.
  `T7RoundTrip` connects the delivered bytes to the reader proofs.
  The build passed and the audit checked 22,194 theorems in 265 modules.
  The differential suite passed 59,695 cases, including 1,716 three-way
  writer comparisons and 3,002 large C/spec writer comparisons.

- **2026-12-30** — `Model.callFunc_model` and `PublicWrite.refines` now
  cover 367 and 368 on the input domain in the T7 table. Stringification
  supports a caller stack prefix. GLB layout preserves unrelated memory
  and clears the total on overflow. The real-token assumption now ranges
  over covered binary64 values. Its previous universal bound on unbounded
  Lean exponent and mantissa fields was impossible to satisfy.

- **2026-12-30** — Translated the rest of the model and memory writers.
  * IDs 340–366 cover object writers and their helpers. ID 367 builds the
    model tree, and 368 writes the JSON or GLB file to memory. The channel
    target and required joints array use helpers 369 and 370. Their parent
    writers now allocate the sampler or name before the child object.
  * The object proofs cover nested ownership transfer, default suppression,
    and disposal on allocation failure. See the table below for the input
    conditions. `PublicWrite.invalid_args` in `T7Public` covers argument rejection.
  * `restoredState_eq` proves the executable stack cache agrees with
    `restoreStack`. It caches the first 16 stack slots after a call.
    Higher addresses use the original lookup.
  * `wr` executes the public MiniC writer, including the second write after
    reading back the output. The previous test repeated the specification
    result in the MiniC column. The large-document cases now have an
    explicit two-way comparison named `wrspec`.

- **2026-12-30** — Locale-independent JSON numbers.
  * All builds use the parser's fixed-size integer operations to generate
    decimal digits from binary64 rounding intervals. The writer emits
    ASCII digits, a dot and an optional exponent. The later formatter
    verification entry describes the MiniC coverage.
  * The JSON tests reject calls to `snprintf` and `strtod` at compile time
    and check bitwise round trips for every normal power of two and its
    two neighbors. The tests require no installed locales.
  * Hosted and freestanding diagnostics share a bounded formatter for
    strings and integers. It uses the JSON integer writers. The formal
    model still treats the resulting bytes and length as external inputs.

- **2026-12-30** — Buffer, buffer view and accessor writers (331–339).
  * `T7ModelBuffer`, `T7BufferView` and `T7Accessor` prove the translated
    functions against `Write.wBuffer`, `Write.wBufferView` and
    `Write.wAccessor`. Each has a body proof, a nested call theorem
    preserving the stack prefix and a top-level `callFunc` theorem.
  * `T7Record` and `T7Fields` compose guarded writes and clean up a
    partially built object on failure. `T7Child` and `T7Sparse` cover
    the sparse object and its two children (334–336). `T7Type` proves
    the type-name lookup (337), including the empty fallback.
    `T7DataUri` and `T7Embedded` cover both temporary allocations and
    their cleanup (338–339).
  * The build and axiom audit passed (21,265 theorems in 217 modules).
    All 59,497 differential cases passed, including 608 focused cases.
    The 238 new cases exercise base64 padding, URI precedence, optional
    fields, numeric bounds, sparse records and allocation failures.

- **2026-12-30** — Asset serialization (330).
  * `T7Asset` proves `tg3__serialize_asset` against `Write.wAsset`.
    The four optional strings precede extras, extensions and ID.
    The first failed write stops subsequent writes and frees the partial
    object. `Asset.call` also restores the caller's stack prefix.
  * The focused differential suite includes 68 asset cases. They cover
    all-omitted and mixed fields, an embedded NUL, a null pointer with
    a nonzero length, both settings of the defaults flag and failures
    at allocation boundaries.
  * The full build and audit passed (21,054 theorems in 205 modules).
    All 59,259 differential cases passed, including 370 focused cases.

- **2026-12-30** — Writer option defaults (329).
  * `T7Options` covers both the null return and initialization of a
    160-byte region at any valid offset. `WriterOptions.callFunc_init`
    relates the entire region to `WriteOptions.bytes {}` and proves that
    bytes outside it are unchanged. The default LP64 build enables
    pretty printing, sets a 1 GiB budget and uses 256 KiB arena blocks.
    The other flags, callbacks and padding are zero.
  * Six `wopts` differential cases compare compiled C, MiniC and the
    specification on zero and nonzero input bytes, including guards
    on both sides of the structure.
  * The full build and audit passed (21,017 theorems in 204 modules).
    The 1,000-sample differential run passed all 59,191 cases, including
    the 302 focused writer helper and options cases.

- **2026-12-30** — T7 proofs for the seven remaining translated helpers.
  * `T7ExtFields` uses the stronger `Extension.call_frame` to write
    an integer (315) or integer array (322) into an extension object.
  * `T7Convert` proves recursive model value conversion (324), including
    tag 6, the unsupported-tag return, nested arrays and objects, and
    replacement of duplicate nonempty keys. `T7Owned` and `T7ValueLoop`
    track ownership and cleanup as sibling calls reuse a stack slot.
  * `T7Members`, `T7Nested` and `T7Extras` compose object updates for
    extras, a fresh extensions map and the optional ID (325).
    `T7Texture` proves the three texture-info writers (326–328),
    including index omission, defaults, scale and strength.
  * `T7TextureSpec` connects those updates to `Write.extMembers`,
    `Write.wTex` and `Write.wScaledTex`, including member order.
  * The full build passed. The axiom audit checked 20,991 theorems
    across 202 modules. The differential tests passed all 296 focused
    helper cases and 194 stack cases.

- **2026-12-29** — T7 model writer helpers and nested stack frames.
  * Heap allocation now stops at block ID 4,000,000,000. The arena
    specification and MiniC use the same limit. `T7Stack` proves fresh
    allocation in a 65,536-slot stack window, restoration of the caller's
    stack prefix and preservation of heap updates. An existing caller slot
    retains the callee's writes. A new local slot disappears on return.
  * `T7Scalar` and `T7SetString` cover setters and appenders (300–306).
    `T7Ensure` covers object and array lookup or insertion (307 and 309).
    `T7Extension` proves that a non-null result of 308 points to the
    requested object after stack cleanup, including replacement of a
    non-object entry. `ObjectEffect` tracks the origin of owned blocks
    and which live blocks an object update preserves.
  * `T7SerializeString` and `T7Defaults` cover optional and required
    strings and scalar default omission (310–314 and 316). `T7Numbers`
    and `T7Strings` cover array construction and serialization (317–321
    and 323), including cleanup after failed construction.
  * `lake build` passed. The axiom audit checked 20,651 theorems across
    193 modules. The 1,000-sample differential run passed 58,889 cases.
    The focused stack test passed 194 cases with the outer frame exposed.

- **2026-12-26** — T7 string construction and reserve.
  * For non-null source pointers, `value_init_string_n_correct` proves
    return 1 and ownership of the copied, terminated bytes.
    `value_init_string_n_fail` proves return 0, a null value and preservation
    of other blocks on allocation failure.
  * `reserve_bytes_parser_no_grow` covers any parser pointer and shared
    buffer fields when capacity suffices. For growth, `reserve_buffer_grow`
    covers byte elements with a null parser. `WriterBuffer.reserve` proves
    the actual call with the pointer and capacity in one struct.
  * `buf_putc_correct` and `buf_append_correct` prove the translated writes
    when the required size including the terminator fits in 64 bits.
    Nonempty append uses a readable source in a separate block.
    `AppendPost.success` gives the concatenated bytes, trailing NUL and
    reusable buffer invariant. Failed growth leaves memory unchanged.
    `buf_append_empty` returns 1 without touching any memory, including
    for an initially empty buffer with no allocated storage.
  * `array_append_take_correct` in `T7Array` proves the translated
    `tg3json_array_append_take` for a valid array and a separate source
    cell with disjoint owned blocks. On success, `ValAt` holds for the
    extended array, the source is null and the old storage is freed.
    Reserve failure keeps the original memory. `ValAt.relocate` moves
    value cells between different offsets while preserving child trees.
  * `object_set_take_n_correct` and `object_set_take_correct` in `T7Object`
    prove `tg3json_object_set_take_n` and `tg3json_object_set_take` for a
    valid object, non-empty NUL-safe key and separate source value with
    disjoint owned blocks. On success, `ValAt` holds for the updated object
    (existing value replaced in place or key/value appended) and the source
    is null. Guard or allocation failure returns 0 and keeps the original
    object fields and source value intact.
  * `value_init_string_correct` in `T7String` proves the NUL-terminated string
    wrapper `tg3json_value_init_string` (translated as id 270, with the
    `value_init_string_n` result assigned to a local for MiniC) for a non-null
    source whose NUL terminator is in bounds. On allocation success it returns
    1 and builds the same `ValAt.string` cell as `value_init_string_n_correct`.
  * `indent_correct` in `T7Indent` proves `tg3json__indent` (translated as id
    271, with each `buf_putc` result assigned to a local `ok` for MiniC) when
    `indent`, `depth` and `indent * depth` are below `2^31` (no signed
    overflow). For `indent = 0` it returns 1 with memory unchanged. For
    `indent > 0` full success returns 1 and appends `\n` followed by
    `indent * depth` spaces (`BufferHolds` / `BufferText`). Failure returns 0
    and preserves the buffer invariant with the bytes appended so far: the
    original text if the newline write failed, or the text, `\n` and `j` spaces
    (`j ≤ indent * depth`) if a space write failed.
  * `itoa_correct` and `itoa_call_dst` in `T7Itoa` prove `tg3json__itoa`
    (translated as id 272). In C it now uses index locals (`i`, `lo`, `hi`)
    and in-place reversal by `tg3json__itoa_loop0` / `tg3json__itoa_loop1`
    instead of a temporary array and pointer subtraction. Given `oo + 22`
    writable bytes in the destination block it writes the decimal ASCII
    of the `int64_t` (including `'-'` and `INT64_MIN`) plus a NUL byte and
    returns the digit/sign byte count (at most 20).
  * `utoa_correct` and `utoa_call_dst` in `T7Utoa` prove `tg3json__utoa`
    (translated as id 273, used by `tg3json__write_exp`). It likewise writes in place and reverses
    with `tg3json__utoa_loop0` / `tg3json__utoa_loop1` (definitionally equal
    to the `itoa` loop bodies, so their loop lemmas are shared). Given
    `oo + 22` writable bytes it writes the decimal ASCII of a `uint64_t`
    (1 to 20 digits) plus NUL and returns the digit count.
  * `write_exp_correct` and `write_exp_call_dst` in `T7WriteExp` prove
    `tg3json__write_exp` (translated as id 274, used by
    `tg3json__format_decimal_digits` in non-stdlib `dtoa`). Writing the
    exponent digits in place through `utoa` avoids a local `tmp[16]` array;
    given `oo + 24` writable bytes and `exp10 != INT_MIN` it writes
    `'e'`, optional `'-'` and the decimal digits of `|exp10|` (plus a NUL
    past the end) and returns the pointer just past the last digit.
  * `format_decimal_digits_correct` and `format_decimal_digits_call_dst` in
    `T7Fdd` prove `tg3json__format_decimal_digits` (translated as id 275, the
    dtoa layout writer): given `ndigits` (1–1024) ASCII digits and decimal
    exponent `dec_exp` in `[-100000, 100000]` (and `oo + ndigits + 32`
    writable bytes), it writes optional `'-'` followed by plain fixed or
    scientific notation and returns the end pointer; `format_decimal_digits`
    uses an explicit `size_t k` subscript cursor (byte-identical refactor).
  * `hex_lower_correct`, `json_escape_byte_correct` and their `_call_dst`
    corollaries in `T7Escape` prove `tg3json__hex_lower` (id 276) and
    `tg3json__json_escape_byte` (id 277, extracted from the string-escaping
    switch of `tg3json__stringify_value_ex`): the latter writes the JSON escape
    (`\"`, `\\`, `\b`, `\f`, `\n`, `\r`, `\t` or `\u00XX`) at `esc` and
    returns its byte length (2 or 6), or returns 0 leaving memory unchanged
    when no escape is needed (given `oo + 6` writable bytes).
  * `is_nan_bits_correct`, `is_inf_bits_correct` and
    `real_token_is_nonfinite_correct` (with their `_call_dst` corollaries)
    in `T7FpClass` prove `tg3json__is_nan_bits` (id 278) and
    `tg3json__is_inf_bits` (id 279, the IEEE-754 exponent/mantissa bit
    masks used by `tg3json__dtoa_c`) and `tg3json__real_token_is_nonfinite`
    (id 280, extracted from the `TG3JSON_REAL` case of
    `tg3json__stringify_value_ex`): the last checks the first byte after
    an optional `'-'` against `'n'`, `'N'`, `'i'`, `'I'` and returns `1`
    for non-finite tokens (`nan`/`inf`) and `0` otherwise.
  * `stringify_quoted_correct` and `stringify_quoted_call_dst` in `T7Quote`
    prove `tg3json__stringify_quoted` (id 281, extracted from the
    `TG3JSON_STRING` case of `tg3json__stringify_value_ex`): given a writer
    buffer, `ptr[0..len)` and a 6-byte scratch escape buffer `esc`, it writes
    the surrounding double quotes and the JSON-escaped bytes (returning 1),
    or returns 0 on the first buffer growth failure (leaving the original
    text intact if the opening quote fails, or a written prefix of the
    escaped text otherwise).
  * `dtoa_special_bits_correct` and `dtoa_special_bits_call_dst` in
    `T7DtoaSpecial` prove `tg3json__dtoa_special_bits` (id 282, extracted
    from the special-value prefix of `tg3json__dtoa_c`): for NaN (`nan`),
    infinities (`inf`, `-inf`), signed zeros (`0`, `-0.0`) and exact `±1`
    (`1`, `-1`) it writes the token bytes at `buf` (without NUL) and returns
    its length, and for all other bit patterns returns `0` without touching
    memory.
  * `write_sep_indent_correct` and `write_sep_indent_call_dst` in `T7Sep`
    prove `tg3json__write_sep_indent` (id 283, extracted from the array and
    object loops of `tg3json__stringify_value_ex`): it appends the comma
    when `i > 0` and the newline plus `indent * (depth + 1)` spaces when
    `indent > 0`, returning 1 with exactly those bytes appended on success
    and 0 on the first buffer growth failure with a prefix of the target
    text present in the writer buffer.
  * `close_container_correct` and `close_container_call_dst` in `T7Close`
    prove `tg3json__close_container` (id 284, extracted from the array and
    object closers of `tg3json__stringify_value_ex`): it appends the newline
    and `indent * depth` spaces when `indent > 0 && count > 0`, then writes
    the closing bracket byte, returning 1 with exactly those bytes appended
    on success and 0 on buffer growth failure with a prefix of the target
    text present in the writer buffer.
  * `write_real_token_correct` and `write_real_token_call_dst` in `T7RealToken`
    prove `tg3json__write_real_token` (id 285, extracted from the `TG3JSON_REAL`
    case of `tg3json__stringify_value_ex`): it runs `real_token_is_nonfinite`
    and appends `"null"` for non-finite tokens or `strlen(numbuf)` token bytes
    otherwise, returning `buf_append`'s `1` with those bytes appended on
    success and `0` with the buffer unchanged on allocation failure.
  * `write_int_token_correct` and `write_int_token_call_dst` in `T7IntToken`
    prove `tg3json__write_int_token` (id 286, extracted from the `TG3JSON_INT`
    case of `tg3json__stringify_value_ex`): it formats the `int64` value into
    `numbuf` with `itoa` and appends the `itoaBytes` token to the writer buffer,
    returning `1` with the token appended on success and `0` on `buf_append`
    allocation failure (buffer text unchanged, `numbuf` holding the `itoa`
    bytes).
  * `write_lit_token_correct` and `write_lit_token_call_dst` in `T7LitToken`
    prove `tg3json__write_lit_token` (id 287, extracted from the `TG3JSON_NULL`
    and `TG3JSON_BOOL` cases of `tg3json__stringify_value_ex`): it appends
    `"null"` for non-boolean types and `"true"` or `"false"` (selected by
    `bval != 0`) for booleans, returning `buf_append`'s result.
  * `write_colon_sep_correct` and `write_colon_sep_call_dst` in `T7Colon` prove
    `tg3json__write_colon_sep` (id 288, extracted from the `TG3JSON_OBJECT` loop
    of `tg3json__stringify_value_ex`): it writes `:` followed by a space when
    `indent > 0`, returning `1` with those bytes appended on success and `0`
    with a prefix of the target text present on allocation failure.
  * `write_string_token_correct` and `write_string_token_call_dst` in
    `T7StringToken` prove `tg3json__write_string_token` (id 289, extracted from
    the `TG3JSON_STRING` case and object key emission of
    `tg3json__stringify_value_ex`): it delegates to `stringify_quoted` (id 281)
    and returns its `1` with `text ++ "\"" ++ quoteBytes ... ++ "\""` appended
    on success, or `0` with a quoted prefix present on allocation failure.
    The object loop now calls it directly for member keys instead of building
    a temporary stack `tg3json_value` and recursing for a single string leaf.
  * `write_open_bracket_correct` and `write_open_bracket_call_dst` in
    `T7OpenBracket` prove `tg3json__write_open_bracket` (id 290, extracted from
    the `TG3JSON_ARRAY` and `TG3JSON_OBJECT` openers of
    `tg3json__stringify_value_ex`): it appends the bracket byte via `buf_putc`
    and returns `1` on success or `0` with the buffer unchanged on allocation
    failure.
  * `write_real_token_at_correct` and `write_real_token_at_call_dst` in
    `T7RealTokenAt` prove `tg3json__write_real_token_at` (id 291, extracted
    from the `TG3JSON_REAL` case of `tg3json__stringify_value_ex`): it stores
    NUL at `numbuf[so + n]` and calls `write_real_token` (id 285), leaving
    `numbuf` updated with that NUL in memory on both success and failure
    and appending `realTokSuffix` on success.
  * `write_key_colon_correct` and `write_key_colon_call_dst` in `T7KeyColon`
    prove `tg3json__write_key_colon` (id 292, extracted from the `TG3JSON_OBJECT`
    loop of `tg3json__stringify_value_ex`): it writes the quoted/escaped key via
    `write_string_token` (id 289) and, only on key success, appends the colon
    separator via `write_colon_sep` (id 288).
  * `json_set_take_correct` / `json_set_take_call_dst` (`T7JsonTake`) prove
    `tg3__json_set_take` (id 293, from `tiny_gltf_v3.c`): it calls
    `object_set_take` (268) and, on failure, frees the incoming value via
    `tg3json_value_free` (110), yielding `VFreePost` for that value from the
    post-`object_set_take` state while retaining `ObjFieldsAt` there. On
    success the value is moved into the object and the source cell is null.
    `json_push_take_correct` / `json_push_take_call_dst` prove
    `tg3__json_push_take` (id 294) analogously over `array_append_take` (269);
    because `array_append_take` leaves memory unchanged on failure, its
    failure outcome is `VFreePost m out s so children` directly. Both C
    wrappers were refactored to bind the call result in a local `int ok` so
    `c2lean.py` accepts them (no sequencing or behaviour change).
  * `json_tree_has_nonfinite_correct` / `json_tree_has_nonfinite_call_dst`
    (`T7NonFinite`) prove `tg3__json_tree_has_nonfinite` (id 295, from
    `tiny_gltf_v3.c`): over a `ValAt`-represented JSON value tree the function
    returns `boolVal (valNonfinite v)` (`1` iff some `TG3JSON_REAL` leaf has
    exponent bits `0x7ff` in the stored raw `b64Bits`, bridged to `x.exp = 2047`
    by `b64NonfiniteBits_of_fits` when `FitsF64 x`) and never writes memory,
    enabling its recursive calls to appear inside loop-condition expressions
    (`ro = true`). Proving it needed enum-constant case labels (`const_int`
    resolving `EnumConstantDecl` values) and general `switch` lowering in
    `c2lean.py` (fall-through groups of sibling statements, `break` at the end
    of a case group), with zero changes to pre-existing generated ASTs.
  * `stringify_value_ex_correct` / `stringify_value_ex_call` (`T7SerValue`)
    prove `tg3json__stringify_value_ex` (id 296, from `tinygltf_json_c.h`),
    the recursive JSON serializer body: over a `ValAt`-represented value tree
    it returns `LeafPost` with `1` and the buffer holding
    `text ++ Write.dump fmt ind depth v` on success, or `0` with some buffer
    prefix on an internal allocation/append failure, while preserving the
    protected `S` frame and the source tree. The proof is by structural
    induction on `ValAt` (bounded by the C depth/indent guards via `IntFit` /
    `vfValRank`) and reuses the verified leaf/container helpers (287-292, 290,
    286). `T7SerBase`/`T7SerLeaf` factor the shared buffer/frame/leaf bridge.
    `stringify_result_body` / `stringify_result_call` (`T7SerResult`) prove
    `tg3json__stringify_result` (id 299): on failure it frees `buf->data`
    (when non-null), writes `*out_len = 0` when requested, and returns `null`;
    on success it allocates a 1-byte NUL buffer when needed, stores the final
    NUL, writes `*out_len = len`, and returns the data pointer while preserving
    protected memory. `stringify_body_ex` / `stringify_callFunc_ok` and
    `stringify_pretty_body_ex` / `stringify_pretty_callFunc_ok` (`T7SerTop`)
    prove `tg3json_stringify` (297) and `tg3json_stringify_pretty` (298): they
    stack-allocate the writer buffer and dtoa scratch block, initialize the
    buffer, reject a null value with `*out_len = 0`, and otherwise execute
    296 then 299, yielding a top-level `callFunc` correctness theorem that the
    returned buffer prefix is `Write.dump fmt ind 0 v` (with `ind = 0` for
    `stringify`, and `ind = indRaw` when `indRaw > 0` else `0` for
    `stringify_pretty`) and `*out_len` matches, while preserving the protected
    frame and out_len block contents as specified.
  * The freestanding C test checks failure, retry, embedded NUL bytes and
    capacity reuse. `tools/check_axioms.lean` audits the imported GlTF
    modules for unexpected axioms and theorem dependencies.
  * `tools/dtoa_check.c` checks both signs and seven significands per finite
    exponent plus one million deterministic random finite values. This tests
    the current formatter. See the checked round-trip theorems below.

- **2026-12-25** -- T7 JSON tree construction.
  * Removed the writer-side `realloc` dependency: `tg3json__reserve_bytes` and
    `tg3json__reserve_bytes_parser` now allocate through `tg3json__mem_alloc`,
    copy the old contents with `memcpy`, and free the old block. The unused
    old-capacity out-parameter of `tg3json__reserve_bytes` is now a by-value
    capacity argument, removing an address-of-local scalar that MiniC cannot
    represent. Struct copies go through the new `tg3json__copy_value_raw`
    (`memcpy` of 24 bytes), and allocation results are assigned to locals so
    the translator emits `.alloc`.
  * New translated functions (ids 252–269): `tg3json__copy_value_raw`,
    `tg3json__strndup_local`, `tg3json__reserve_bytes`,
    `tg3json__reserve_bytes_parser`, `tg3json__buf_append`,
    `tg3json__buf_putc`, `tg3json_value_init_null/bool/int/real/string_n/array/object`,
    `tg3json_object_get_mut[_n]`, `tg3json_object_set_take[_n]`, and
    `tg3json_array_append_take`.
  * `GlTF/C/Proofs/T7Tree.lean` proves the pure value constructors:
    `value_init_null_correct`, `value_init_bool_correct`,
    `value_init_int_correct`, `value_init_real_correct`,
    `value_init_array_correct`, and `value_init_object_correct`. They execute
    the translated bodies and establish `ValAt` for the resulting value cell.
    `copy_value_raw_correct` proves the 24-byte copy writes exactly the source
    bytes to the destination cell. It also proves
    `b64Bits (Binary64.ofBits bits) = bits` for every `bits < 2^64`.
  * `strndup_local_fail` / `strndup_local_success` prove the allocation,
    copy, NUL termination and ownership contract of `tg3json__strndup_local`;
    `object_get_mut_n_in_ev` / `object_get_mut_in_ev` in `T5Lookup` prove the
    mutable object lookup wrappers (ids 265/266) return the same member as
    `tg3json_object_get_n`.
  * The parser-side reserve is verified as well:
    `reserve_bytes_parser_correct` refines `tg3json__reserve_bytes_parser` on
    the grow path with a non-null parser. The refinement `ReserveParserPost`
    adds the parser-specific effects to `ReservePost`: the `*capacity` cell is
    written with the new capacity, the `*ptr` cell with the new block, and the
    parser's `allocated` counter (struct offset 56) is bumped by
    `new_bytes - old_bytes`. The `max_single_alloc` (offset 40) and
    `memory_budget` (offset 32) guards either fire (returning 0 with memory
    unchanged) or pass, and the overflow guard rejects
    `es != 0 && new_cap > UINT64_MAX / es`. Supporting lemmas: `exs_rp_set_delta`
    (the `delta` conditional), `evMaxChkFalse` / `evBudChkFalse` (the guard
    conditions evaluate to false when they pass), `splice_take_drop_self`, and
    `evLoadU64Field` (a `u64` load through a struct field).
  * The reserve helper is now verified: `GlTF/C/Proofs/T7Tree.lean` proves
    `reserve_bytes_no_grow_correct` (no-op when `needed ≤ cap`),
    `reserve_bytes_grow_correct` (calls `tg3json__grow_cap` for the new
    capacity, checks the `es != 0 && nc > UINT64_MAX / es` overflow guard, and
    either returns 0 or hands off to the tail), and
    `reserve_bytes_tail_correct` executes the load/set/alloc/null-check/
    memcpy/free/store tail. The refinement is stated as `ReservePost`: on
    failure memory is unchanged; on success the new block is fresh with
    `new_bytes` bytes, the old block's first `old_bytes` bytes are copied (all
    zeroed when the old pointer was null), the old block is freed, the caller's
    pointer cell is updated, and every other block (including the allocator
    metadata) is preserved. The wrapper also returns `lc' 8` = the new
    capacity.
- **2026-12-24** -- T7 base64 encoder.
  * C: `tg3__b64_char` and `tg3__b64_encode` are translated (function ids 250,
    251) and `GlTF/C/Proofs/T7B64.lean` proves their bodies. `b64_char_correct`
    returns `b64Char v`. `b64_encode_body_fail`: if allocation fails, the
    function returns `NULL` and leaves memory unchanged, including `*out_len`.
    `b64_encode_body_success`: on successful allocation it returns a fresh
    block holding `b64Encode input ++ [0]`; for a non-null `out_len` it stores
    `enc_len = ((n + 2) / 3) * 4` there. The result also records freshness of
    the new block (`m nb = none`, `m1 nb = replicate (enc_len + 1) 0`) and that
    only the new block, the allocator metadata and `*out_len` change.
  * Preconditions are `n < 2^62`, `ib ≠ allocMetaBlockId`, and a live
    `out_len` pointer outside the metadata block (or a null `out_len`). The
    encode loop is proved by induction over chunks (`enc_loop_at`) against
    `GlTF.Write.b64Encode`, with no UB and termination.
  * The rest of the serializer (`tg3_write_to_memory`) remains at the
    specification level and is compared with the C code by tests.
- **2026-12-24** -- T7: a written model reads back.
  * `GlTF/Write.lean` specifies the writer (`write`: JSON tree, text, GLB
    container) and a reader of all members (`readDoc`; `Model` has only those
    that validation needs).
  * `write_read` (`WriteDoc`): reading the file that `write` makes for `m` gives
    `norm m`, for `.gltf` and GLB v2/v3, indented or not, with or without defaults
    and embedded buffers. `norm` differs from `m` in this: numbers in extras and
    extensions are as their text reads, extensions have the lights, emitters and
    LODs that were written into them, and `byteLength` and embedded URIs are
    filled in.
  * `parsed_written` (`WriteCore`): if a C parse function returns `TG3_OK` for that
    file (`Parsed`/`ParsedGlb` of T6), the output struct holds the model that was
    written, as far as `Model` goes, and it is valid. `core_norm`: apart from
    a `byteLength` of 0, it is the same model.
  * The conditions are in `Ok`; `sample_ok` shows that a small model meets them.
  * **The C writer itself is not verified.** It is compared with `write`, byte
    for byte, by `cdiff.py` (`wr`). See "What is trusted".
  * The comparison and the proof found bugs in the C writer, now fixed: doubles
    within 1e-12 of the default were dropped; so was a `pbrMetallicRoughness` with
    only extras or extensions (and leaked), and other members of an extension
    into which a light, emitter or LOD was written; top-level lights and audio
    were not written unless the raw extensions had them; the members that the
    parser requires (`path` of a channel, `type` of a camera or light, `joints`)
    were left out if empty, so that the file could not be read.
- **2026-12-24** -- percent-encoded URIs of external buffers.
  * C change: `tg3__parse_buffer_file` decodes the URI (`tg3__percent_decode`)
    before it checks and opens it, so `my%20file.bin` is the file `my file.bin`.
    Before, the file was looked up under the encoded name. A `%` without two
    hexadecimal digits after it stands for itself, so names such as `100%.bin`
    still work. `tg3_buffer.uri` keeps the URI as written.
  * `percentDecode` is the specification, `ExtPercent.percent_call` the proof
    for the C loop. The safety check `uriSafe` is on the decoded name, so an
    escaped `..`, separator or NUL cannot get past it. The path of a buffer is
    now `uriPath dir uri = joinPath dir (percentDecode uri)`.
  * `cdiff.py` has encoded, partly encoded and malformed URIs.
- **2026-12-24** -- external files belong to their buffers.
  * `joinPath dir uri` specifies the path of an external file, `dirOf` the
    directory of the file that `tg3_parse_file` reads. The proofs of
    `tg3__external_path` and `tg3__dir_len` now give these exact strings, not
    only their lengths. `fromJson` looks files up by buffer and URI (`Files`).
  * The callbacks' script is now a sequence of answers, one per call, whose
    length does not depend on the question: `scriptAt sc k` is where the answer
    to call `k` starts, and `fileOf` is the file it gives for a path. An answer
    can be for one path only, so `read_file` may depend on the path.
  * `TG3_OK` now says for each external buffer: its data is what the script gives
    for the path of its URI in some call (`Served`, `ParsesP`). The entry
    below claimed "a file that the script delivers", but its `scriptData` could
    start at any byte of the script, even inside an answer, so that statement
    was weaker than it sounds. This one replaces it.
  * `T6Files`: if `read_file` reads from a file system `fs` (`ReadsFrom`; it may
    still fail at any time), the model is the one of the specification for `fs`:
    the buffer with the URI `u` has the contents of `fs (joinPath dir u)`
    (`ParsesP.files`, `ParsedFile.files`). `scriptFor_reads`: such callbacks
    exist for every list of files.
  * `cdiff.py` has cases with several files that are each given only for
    their exact path, also with swapped or slightly wrong paths. Ten bugs planted
    in the C path code were all caught.
- **2026-12-24** -- contents and lifetime of buffer data.
  * `Buffer.data` in the specification is now either the bytes of the buffer
    (`.bytes`) or, for a BIN chunk with `borrow_input_buffers`, the address of
    the chunk in the caller's input (`.borrowed`). `fromJson` takes the BIN chunk
    and the external files as bytes instead of sizes.
  * T5 and T6 prove it for all three sources: BIN chunk, data URI
    (`DataUri.decode`) and external file. `TG3_OK` means that `data.data` points
    at `data.count` bytes with the contents that the specification says, in
    memory that the model owns. As part of `Kept` this stays true
    after the input, the options and the files are gone.
  * `ParsedAuto.data`, `ParsedFile.data`: without borrowing every buffer is of
    the `.bytes` kind. `tg3_parse_file` never borrows (`ParsedFile`): its core now
    clears the option itself, which moved from the unverified wrapper into
    `tg3__parse_file_core`. Without that line the theorem would not hold,
    which is the use after free fixed in the entry below.
  * The contents of an external buffer are those of a file that the
    callbacks' script delivers (made precise in the entry above).
  * `cdiff.py` compares the bytes of every buffer, and the offset of borrowed
    ones, and has cases for BIN chunks with and without borrowing. Eight bugs
    planted in the C buffer code were all caught.
- **2026-12-23** -- `tg3_parse_file` and the file and stream callbacks.
  * New statement `Stmt.ext` for a call of `fs.read_file`, `fs.free_file` or a
    stream callback. `extStep` (`Semantics.lean`) is the contract: a call that
    breaks the parser's side is UB, so "no UB" proves that the parser keeps it;
    what the callback does is read from an arbitrary script, so the theorems
    hold for every behaviour that the contract allows.
  * The parser's side: `path` is readable with a NUL after `path_len` bytes, the
    outputs are writable, `free_file` gets the last file that is still open with
    its exact pointer and size, a stream callback gets a readable element.
  * T5 and T6 now hold with these callbacks: `fromJson` takes the sizes of
    the external files (`Files`), and `CorePost` says that with a `free_file`
    no file stays open (`ExtTo`). `file_core_ok` / `file_core_reported`
    (`T6File`) cover `tg3__parse_file_core`: `TG3_OK` means that the model is
    the one of the bytes that `read_file` delivered.
  * `Kept`: the parsed model stays valid whatever becomes of the caller's other
    blocks (input, options, scratch objects, files). (Buffer data followed
    later, see the entry above.)
  * Five defects in `tiny_gltf_v3.c` found on the way, all fixed, with
    regression tests in `check_external_files` (`tests/tester_v3_c.c`):
    a stack buffer overflow in `tg3_parse_file` for a directory of 4096 bytes or
    more; a model that pointed into the freed file with `borrow_input_buffers`
    (now ignored by `tg3_parse_file`); `TG3_OK` and an empty buffer when
    the path of an external buffer is too long; buffers of `/m.gltf` looked up
    in the current directory; a copy from a null pointer when `read_file`
    reports success without data but with a size.
  * `cdiff.py` has `cbf` / `cbferr` cases: scripted callbacks through all four
    entry points (`--n 1000`: 51 117 cases, 0 mismatches). Seven bugs planted in
    the C file code were all caught.
- **2026-12-23** -- the parser proofs and the error stack are linked.
  * `Stmt.sink` is stricter: its arguments must fit the C function, and the
    first must be the caller's error stack (block `errBlockId`) or null
    (`sinkOk`). Anything else is UB, so every T2, T5 and T6 theorem now also
    says that each report goes to the caller's error stack. The T6 theorems
    gained the matching assumption about the `errors` argument.
  * `execP` (`Push.lean`) is `execStmt`, except that a `.sink` runs the C
    function behind it on the memory of the error stack. The results of
    `tg3__format_error` are arbitrary, one per push.
  * `ExS.reported` (`ErrLink`): whenever a run succeeds under `execStmt`, it
    succeeds under `execP` with the same result and the same parser memory, the
    error stack stays well formed, every push of severity "error" is counted,
    and entries appear in order (one is missing only if there was no room).
  * `json_core_reported`, `glb_core_reported`, `auto_core_reported`
    (`ErrParse`): the T6 theorems in that form. `free_after`:
    `tg3_error_stack_free` afterwards releases every block the reports took.
    `callerErr_ok`: the assumption can be met.
  * `Mono.lean`: more fuel never changes a MiniC result.
  * Limit: the parser and the error stack have separate memories, each with its
    own allocator state; see "What is trusted".
  * `cdiff.py` has `entryerr` cases: severity, code, offset, path and literal
    message of every error a parse reports, C against `execP`.
- **2026-12-23** -- the error stack (`tg3_error_stack`) is verified.
  * `StackAt` (`ErrPool`) describes a stack in memory: the entry array, the
    blocks of the message pool and the counters. `Mv` says what an operation
    may change: only the struct and blocks the stack owns; blocks it gives up
    are released; stored messages never move or change.
  * `record_ok` (`tg3__error_record`): the counters always move; the entry is
    appended unless the 67,108,864-entry limit is reached or the allocator
    refuses. `record_text_ok` (`tg3__error_record_text`): for every buffer and
    every `tg3__format_error` result, the message is a NUL-terminated copy of the
    (truncated) text, or a fixed text if there is no memory for it.
  * `init_ok`, `free_ok` (each block released exactly once, the stack is empty
    and usable again), `no_leak`, `has_error_ok`, `count_ok`, `get_ok`, and the
    `*_null` theorems for a null stack.
  * C changes: the entry array grows by allocate, copy and free instead of
    `realloc`; its capacity no longer wraps at 2^32; an error that cannot be
    stored still sets `has_error` and `error_count`. `tg3__error_push` and
    `tg3__error_pushf` are wrappers around the two verified functions, and the
    compiler now checks their format strings.
  * Not proved: `tg3__format_error`; that the `json_path` and literal message pointers
    stay valid (they are string literals in the current source).
  * `cdiff.py` has `errs` cases: operations with allocation failures, contents,
    frees and leaks.
- **2026-12-23** -- T6 complete: `tg3_parse`, `tg3_parse_glb`, `tg3_parse_auto`.
  * `json_core_ok`, `glb_core_ok`, `auto_core_ok` (`T6Parse`): for any input
    bytes below 4 GiB the parse terminates without UB. Among the blocks of the
    caller, only the output struct and the scratch objects change. `TG3_OK`
    implies `Parsed`: the GLB framing (if any) follows `Glb.parseFrame`, the
    text is a document by `parseDocument`, `fromJson` gives a model, that model
    passes `Validate.validate`, and the output struct holds it and owns the
    arena it lives in.
  * `Parsed.safe`: with index and range validation on (the default) the model
    is `WellFormedSafe`. `Parsed.strict`: with `TG3_STRICT` as well it is
    `WellFormedStrict`.
  * `*_no_model`, `*_no_data`: null model or data. `callerMem_env`: the
    assumptions can be met, for every input below 4 GiB.
  * Assumptions: `options` is null or a struct with `fs.read_file` and `stream`
    null, `store_original_json` 0, `parse_float32` 0 or 1 and a memory budget
    below 4 GiB (`OptB`); the argument blocks are distinct; for GLB and auto,
    `data` and `size` are a whole block. The verified configuration is built
    without `TINYGLTF3_ENABLE_FS`.
  * C changes, behaviour unchanged: the public functions are now wrappers that
    declare the scratch objects, choose the allocator and call
    `tg3__parse_{json,glb,auto}_core`. These cores and `tg3__arena_create` are
    in the verified core. The wrappers, `tg3__select_allocator`,
    `tg3_parse_file` and the error stack are not.
  * Correction to T5: `World.from_json_ok` as first committed assumed that
    `model->arena_` was still null, but `tg3_parse` sets it before the call, so
    the theorem did not apply to its caller. It now holds for any value of
    `arena_` and says that the value is kept.
  * Not proved: when a parse must succeed, which error code a failure gets, and
    what `arena_` is after a failure. Running out of memory while parsing the
    JSON text is reported as `TG3_ERR_JSON_PARSE`.
  * `cdiff.py` runs the public functions on whole, partly damaged files
    (`entry`, `entryspec`).

- **2026-12-23** -- T5 complete: `tg3__parse_from_json`.
  * `FromJson.fromJson` specifies the model of a JSON document, or `none` if
    the input is at fault. It covers the fields the validator reads; the
    contents of extras, extensions and buffer payloads are not specified, only
    proved safe to build.
  * C changes, needed by the translator, behaviour unchanged: object, array and
    section parsers assign call results to locals first. One fix: a data-URI
    buffer with `byteLength` 0 whose decoding runs out of memory is now
    reported instead of accepted with an empty payload.
  * `World.from_json_ok` (`T5Model`): for any JSON tree the call terminates
    without UB. Either it returns a nonzero code with an error recorded, or
    `fromJson` gives a model, the output struct holds it (`ModelC`) and the
    code is `Validate.validate` of it. In both cases only the output struct,
    the arena and the error state of the context change.
  * `World.modelLayout` (`T5Layout`): such an output has the `ModelLayout` of
    the T2 theorems. `World.DocR.ok` combines them for a return value of 0, and
    `model_init_raw` (`T6Raw`) proves the initial state of the struct.
  * T2 hypotheses relaxed to what a parsed model provides: strings need 12
    readable bytes instead of 16 (the rest is padding), and meshes and
    animations 28 and 44 instead of 32 and 48.
  * Assumptions: no file, stream or original-JSON callbacks (`fs.read_file` and
    `stream` null, `store_original_json` 0), strings below 4 GiB, an arena
    budget below 4 GiB, and a JSON tree and BIN chunk in blocks separate from
    the arena, the context and the output. T6 has to establish them.
  * Not proved: that a document `fromJson` accepts is accepted by the C code. A
    failure records an error, but the theorem does not say whether the input,
    a limit or memory was the cause.
  * Known leniencies the specification reproduces: string arrays that are not
    arrays are ignored and non-string entries become empty strings; non-numbers
    in fixed-size number arrays read as 0; members of the wrong container type
    are ignored.
  * `cdiff.py` compares whole documents field by field (`mdl`, `mdlspec`).

- **2026-12-22** -- T5: model strings and allocations.
  * C rewrites, behaviour unchanged: `tg3__ctx_str` writes through an output
    pointer instead of returning a struct (`tg3__arena_str` is gone), and the
    array parsers assign call results to a local before testing them.
  * `T5Step` is the frame layer for the model builder. `Env` is the state (arena
    plus parse context); `StepTo` says the arena only grows and that nothing
    readable before changes outside one output region; steps compose. Outputs
    may lie inside arena blocks. `Env` assumes an arena budget below 4 GiB.
  * `T5String` proves `tg3__ctx_out_of_memory`, `tg3__ctx_alloc` (is
    `Arena.alloc`), `tg3__ctx_str` and `tg3__parse_string`. For
    `parse_string_exs` this means no UB, and the result follows
    `field toString?`: the output is a NUL-terminated copy in newly allocated
    memory, or an error is recorded. If memory runs out, both error flags are
    set and the output is empty. Assumes a non-empty key, a string shorter than
    4 GiB, and a JSON tree in blocks separate from the arena, the context and
    the output.
  * The lookup theorems now say which blocks the value found lives in
    (`OptValIn`).
  * Translated and compared by cdiff (new `afield` cases, with memory budgets
    that make allocations fail), not proved yet: `tg3__array_count_ok`,
    `tg3__parse_number_array`, `tg3__parse_int_array`,
    `tg3__parse_string_array`, `tg3__parse_number_to_fixed`.

- **2026-12-22** -- C change for T5: no silent loss when memory runs out.
  * Strings and nested arrays (primitives, attributes, targets, animation
    channels/samplers, extras, extensions, raw JSON copies) that could not be
    allocated were dropped, and the parse could still return `TG3_OK`.
    `tg3__ctx_alloc` and `tg3__ctx_str` now record the failure in the parse
    context, and `tg3__parse_from_json` returns `TG3_ERR_OUT_OF_MEMORY`, before
    a stream callback sees the incomplete elements. T5 needs no exception for
    this case.
  * Number and int arrays already reported the error, but the parse returned
    `TG3_ERR_JSON_PARSE`; it now returns `TG3_ERR_OUT_OF_MEMORY` too.
  * Buffer payloads keep their own error codes.
  * `check_every_model_alloc_failure_reported` fails each arena allocation of a
    test document in turn.

- **2026-12-22** -- T5 started: value queries, number narrowing and scalar
  field parsers:
  * **C bug found and fixed:** `tg3__json_number_to_uint64` capped doubles at
    2^64 - 2^12 instead of the documented 2^64 - 2^11, so the largest double
    below 2^64 was rejected. The new cdiff `num` cases found it;
    `check_uint64_upper_bound` in `tests/tester_v3_c.c` covers it.
  * `GlTF/FromJson.lean` starts the model-construction specification: which
    numbers are integers (`3.0` is, `3.5` is not), the `int32`/`uint64`
    ranges, member lookup (first match wins) and `field` (missing, optional,
    wrong type).
  * MiniC gained `f64OfInt` (nearest-even) and `f64ToInt` (truncation, UB when
    out of range). `f64OfInt_spec` ties the first to `roundToBinary64`.
  * Verified against that specification: `tg3__isfinite`,
    `tg3__json_is_number/object/array`, `tg3__json_number_to_int32/uint64/double`,
    `tg3json_array_size/get`, `tg3json_object_get[_n]`, `tg3__json_get`
    (`T5Num`, `T5Query`, `T5Lookup`), and `tg3__parse_int/uint64/double/bool`
    (`T5Field`): no UB, 0 is returned exactly when an error is recorded in the
    context, and nothing but the output or that flag is written.
  * These theorems need a non-empty key (an empty one would pass a null
    pointer to `memcmp`), a value tree as built by the T4 parser, and number
    payloads that fit their C type (`NumFits`). `T5Fits` proves that every
    number in a tree built by the T4 parser does (`parseDocument_fits`,
    `DocPost.fits`).
  * The translator accepts `do { ... } while (0)` without `break`/`continue`.
    The two integer parsers assign the conversion result to a local first
    (behaviour unchanged). cdiff: new `num` and `field` cases.
  * `tg3__json_has` is translated but not verified yet.

- **2026-12-22** -- T2 layout generalised; the gap reported below is closed:
  * Every array location in `ModelLayout`, `SpecModelLayout` and the relations
    under them is now a block plus offset (`Loc`), and strings (`StrAt`) are
    located the same way. A pointer field is constrained only when its array
    or string is non-empty, so absent arrays may be null.
  * A null morph-target slot is allowed when that target has no attributes
    (`TargetSlot`), in both the verdict and the reporting pass.
  * All T2 theorems, including `validate_model_call`, hold for the general
    layout. `modelLayout_empty` (`T2LayoutEmpty.lean`) shows it is satisfiable
    by an empty model whatever its array pointers hold, null included. That
    the parser's output satisfies it in general is T5.

- **2026-12-22** -- T5 preparation, and a gap found in T2:
  * **Gap:** the T2 theorems assume `ModelLayout`, which requires every array
    pointer to be non-null and at offset 0 of its own block. No parsed model
    has that shape: absent arrays are null, and arena pointers start at offset
    32 or later (`modelLayout_not_null`, `modelLayout_not_arena` in
    `T2LayoutLimits.lean`). The T2 theorems are correct as stated but do not
    yet apply to the parser's output. `ModelLayout` and the array relations
    under it must be generalised to a block plus offset, and to null pointers
    for empty arrays, before T5/T6 can use them. (Closed, see the entry above;
    `T2LayoutLimits.lean` was removed.)
  * `tg3__error_pushf` no longer writes to the arena: messages go to the error
    stack's own pool. The `Stmt.sink` assumption (no effect on modelled
    memory) was false for the arena copy, including in the T2 reporting passes.
  * Errors found while building the model are recorded in `tg3__parse_ctx`
    (`has_error`), so the result no longer depends on whether the caller
    passes an error stack.
  * A top-level array that cannot be allocated now returns
    `TG3_ERR_OUT_OF_MEMORY`; it used to be dropped, possibly with `TG3_OK`.

- **2026-12-22** -- T4 complete: a return of 0 now always has a reason:
  * `Refused` (tree calls) and `DocWhy` (document calls, now part of the
    conclusions of `parse_impl_call`, `parse_n_opts_correct`,
    `parse_n_correct`, `parse_correct`): the text is not a valid document, a
    resource ran out (`DocLow`), or the document nests deeper than the depth
    limit (`Value.height`, 256 when the limit is given as 0).
    `DocPost.accept` is the converse reading: a valid document within the
    depth limit is parsed to its value unless `DocLow` holds.
  * `DocLow` is about the resources used during the call, not about whether a
    limit is configured. With `N` the length of the block holding the text and
    `reqMax N = 48 N + 192`, it needs one of: fewer than `reqMax N + 3168`
    bytes (or no block ids) left in the allocator model on return;
    `max_single_alloc < reqMax N`; `max_string_length < N`; or the bytes drawn
    from the allocator within `reqMax N` of `memory_budget`.
  * These bounds are sufficient, not tight: a small document near such a limit
    may be accepted by the code although the theorem does not promise it. `N`
    is the whole block, so for a GLB chunk it includes the bytes around it.
    The bytes drawn are not bounded in terms of `N`.
  * The proofs carry a ghost total in the parser state (`PV.tot`, `AccV`) that
    ties `parser->allocated` to the allocator model.

- **2026-12-22** -- T4 JSON document parser and public entry points verified:
  * `T4ParseImpl.lean`: `parse_impl_call` (`tg3json__parse_impl`),
    `parse_n_opts_correct`, `parse_n_correct` and `parse_correct` for the
    wrappers `tg3json_parse_n_opts`, `tg3json_parse_n`, `tg3json_parse`.
    For a text inside a live block (below 4 GiB) and a writable output cell,
    the call terminates without UB and establishes `DocPost`: return 1 means
    `Json.parseDocument` accepts the text and the output holds that value in
    fresh blocks; return 0 leaves a null value and nothing allocated,
    including the parser and scratch blocks. No other block changes, and
    `*out_error_pos` is null or points into the text (this is what makes the
    callers' `error_pos - data` defined; `ErrOK` was strengthened for it).
  * Assumed by these theorems: non-null text and output pointers,
    `parse_float32` equal to 0 or 1, an `options` pointer that is not null,
    and `begin <= end` in one block for `tg3json_parse`.
  * `cdiff.py` runs its cases in parallel shards (same cases, same checks).
  * Remaining for T4: valid input within the configured limits and available
    memory must be accepted (return 0 is still allowed on any input).

- **2026-12-22** -- T4 JSON tree parser: value, array and object verified:
  * `T4TreeParse.lean` closes the induction over the remaining input:
    `value_claim_all`, `array_claim_all`, `object_claim_all` for
    `tg3json__parse_value`, `tg3json__parse_array`, `tg3json__parse_object`.
    For every in-bounds input the calls terminate without UB. A return of 1
    means the specification `Json.parseValue` accepts the input, the cursor is
    behind the value, and the output cell holds exactly the specified value in
    freshly allocated blocks. A return of 0 leaves the output cell unchanged
    and every block allocated by the call released.
  * The claims do not yet say when the calls must succeed: a return of 0 is
    allowed on any input (depth, budget, string-length and allocation limits
    are not yet singled out as the only reasons to reject valid input).
  * Supporting files: `T4TreeFrame` (values survive unrelated writes and block
    moves), `T4TreeStep` (running parser state), `T4TreeContainer` (the code
    shared by arrays and objects), `T4TreeSuffix`, `T4TreeArray`,
    `T4TreeObject`, `T4TreeValue`. Also new: `grow_parser_correct`,
    `parse_number_correct`, `f64_to_f32_widen_bits_correct`,
    `value_free_correct`.

- **2026-12-22** -- T4 JSON tree parser: translation fix and helper proofs:
  * `tg3json__parse_object` stored the result of `tg3json__parser_alloc`
    directly into memory, which was translated as a read-only expression call
    and was therefore UB in MiniC for every non-empty object (found by the
    cdiff `doc` cases). The C now assigns it to a local first (behaviour
    unchanged), and `c2lean.py` rejects expression-level calls to any
    function that writes, allocates or frees.
  * `T4ValueFree` (loops of `tg3json_value_free`), `T4F32` (binary32 widening
    lemmas), `T4Number` and `T4TreeAux` (`init_value_correct`,
    `grow_cap_correct`, `parser_alloc_correct`) are now part of `lake build`.

- **2026-12-21** -- T4 `tg3json__parse_f64_c` verified:
  * JSON number conversion now has a machine-checked refinement:
    `GlTF/C/Proofs/T4F64Wrapper.lean` proves `parse_f64_c_correct` for
    `tg3json__parse_f64_c` against `Json.parseF64Spec`. For any input span
    with an 8-byte output slot and the 3064-byte scratch block, the call is
    UB-free and terminates; it returns the exact nearest-even finite binary64
    bits (sign preserved, JSON zero sign included) exactly when the whole span
    is a valid JSON number that does not overflow, and returns 0 leaving
    `*out` and all non-scratch memory unchanged otherwise. Overflowing finite
    literals are rejected, not converted to infinity. Malformed numbers and
    trailing bytes are rejected.
  * `tinygltf_json_c.h` splits the translated path into scratch state
    (`tg3json__f64_scratch`, no parser struct field), decimal scanning with
    sticky tracking, exact bignum scaling and `bn_round`; dependencies
    (`bn_from_digits`, `bn_shl`, `bn_mul`, `bn_div_rem`, ...) are translated
    and their helper proofs live in `T4Bignum*.lean`. The untranslated
    `parse_number` driver still calls `parse_float32` and builds the JSON
    tree; the JSON tree parser and `parse_float32` remain unverified.
  * `T4F64Round.lean` proves `f64_round_correct` and the value bridge:
    `tg3json__f64_round` outputs `roundLexemeBits n` for a scanned nonzero
    lexeme, using the truncated 800-digit value plus sticky flag. The proof
    shows the exact decimal lies in the truncated grid interval, rules out
    rounding midpoints and the overflow threshold inside that interval via
    short-decimal bounds for finite binary64 midpoints (`F64Sticky.lean`),
    and composes normal/subnormal scaling-nearest proofs and rounding
    carries.
  * `T4F64Scan.lean` / `T4F64Wrapper.lean` prove `tg3json__f64_scan`
    (`f64_scan_correct`) and compose it with rounding; `GlTF/Tests.lean`
    covers the new f64 bitcast evaluation cases. Differential testing
    (`cdiff.py --n 1000`) adds `f64` literals (edge cases, ties, sticky
    midpoints, subnormal/overflow boundaries and random long strings):
    31 109 cases, 0 mismatches. `make -C tests run` passes all testers,
    including exact decimal boundary/sticky vectors in
    `tests/tester_v3_json_c.c`. All new theorems depend only on
    `propext`, `Classical.choice`, and `Quot.sound`.

- **2026-12-20** -- T4 rounding-error bound:
  * `min_le_half_den`, `rat_div_le_of_mul_le` and
    `roundQuotRem_error_le_half`:
    ```lean
    absRat ((Q + r/den) - roundQuotRem Q r den) ≤ 1/2
    ```
  * expresses the nearest-even decision in units of the grid step: the chosen
    mantissa is at most half a step from the exact value, the key bound for
    cross-binade domination.
- **2026-12-20** -- T4 `twoPow` monotonicity:
  * `twoPow_ge_one` and `twoPow_mono` (`a ≤ b → 2^a ≤ 2^b`), the order
    facts cross-binade domination needs for non-negative exponents.
- **2026-12-20** -- T4 overflow-aware rounding specification:
  * `Binary64.maxFinite` (`DBL_MAX`), `maxFinite_finite` and
    `maxFinite_toRat = (2^53-1) * 2^971`;
  * `roundThreshold = maxFinite + 2^970` (halfway to the next magnitude) and
    `maxFinite_lt_threshold`;
  * `RoundsTo q o`: `some x` means nearest-even and `|q|` below the threshold,
    `none` means overflow (`threshold ≤ |q|`), with
    `roundsTo_some_below`, `roundsTo_none_iff` and
    `not_roundsTo_some_of_none`.
- **2026-12-20** -- T4 nearest mantissa on the subnormal grid:
  * `subnormal_grid_nearest`: for the fixed exponent `2^-1074`, the mantissa
    `roundQuotRem Q r den` minimizes the Rat distance to `(Q + r/den)*2^-1074`
    over all grid points;
  * `subnormal_toRat_nearest`: the same for actual subnormal `Binary64`
    values (`m < 2^52`, `Q+1 < 2^52`), using `subnormal_toRat`.
- **2026-12-20** -- T4 nearest mantissa in a normal binade:
  * `pow2_pos`, `rat_natCast_le` (Nat casts are monotone), `absDiff_add_left`;
  * `normal_toRat`: for `E ≥ 1`, `⟨false,E,mant⟩.toRat` is
    `(2^52+mant) * pow2 (E-1075)`;
  * `normal_grid_nearest`: using `dist_transport` and
    `roundQuotRem_global_min`, the mantissa `roundQuotRem Q r den` minimizes
    the Rat distance to the exact value `(2^52+Q + r/den) * 2^(E-1075)` over
    all mantissas of the binade.
  * Remaining for full `IsRNE`: domination of values in other binades and
    overflow to non-finite.
- **2026-12-20** -- T4 string lexer verified: `tg3json__parse_string_raw`:
  * new `GlTF/C/Proofs/T4String.lean` proves `parse_string_raw_call`. For any
    input span `[cur, end)` and two output slots, the call is UB-free and
    terminates. Returning 1 means `Json.parseStringRaw` accepts the input:
    `*out_str` is NULL for an empty string, otherwise a fresh NUL-terminated
    block holding exactly the decoded bytes; `*out_len` is their length, and
    `cur` is just past the closing quote. Whenever the spec rejects, it
    returns 0. Every return-0 path frees the scratch buffer and leaves no new
    live block, and `error` is set. Memory outside the parser struct and the
    two slots is unchanged. A return of 0 is also allowed on allocator or
    budget failure and on `max_string_length`, so 0 alone does not mean the
    input was invalid.
  * the pieces: `T4StrBase.lean` (the parser struct as an exact 104-byte
    image `PV.enc`; buffer, allocator and frame invariants),
    `T4StrBuf.lean` (`sbuf_reserve/append/put/utf8`: growth by alloc +
    `memcpy` + free, fresh blocks, old buffer freed, `utf8Encode`),
    `T4StrEsc.lean` (`str_escape` against the new spec `Json.escDecode`,
    including surrogate pairs and the strict rejections; `stringLoop`
    unfolding lemmas), `T4StrFail.lean` (`set_error`, `str_fail`).
  * `hex4_correct` now takes the output pointer at any offset (`&parser->ucp`).
  * all theorems use only the three standard axioms.

- **2026-12-20** -- T4 string lexer refactored for translation; strict `\u`:
  * `tg3json__parse_string_raw` now rejects malformed `\u` escapes (bad or
    truncated hex digits) and unpaired surrogates, as RFC 8259 requires.
    It used to skip them silently: `"\uZZZZ"` parsed as `ZZZZ`, and
    `"\uD800x"` as `x`. Regression cases are in `tests/tester_v3_json_c.c`.
  * Everything else is byte-identical: an old-vs-new run over 200 000 random
    string literals (escapes, control bytes, truncation, memory and length
    limits) differs only where the new parser rejects at a `\u` escape.
  * Shape changes for the translator: the scratch buffer lives in the parser
    struct (no local struct), allocation goes through `tg3json__mem_alloc` /
    `tg3json__mem_free(ptr, size)` (growth is alloc + `memcpy` + free with
    the same doubling and budget accounting), the `switch` and `goto`s are
    gone, and calls that write memory are `ok = f(...);` statements.
    `tg3json__buf_append` / `tg3json__buf_putc` are unchanged (stringify).
  * MiniC: `evalBin .sub` on two pointers into the same object is their byte
    difference as a `long`; the translator emits it only for byte-sized
    pointees.
  * Spec fix: `Json.stringLoop` looked for a surrogate pair's second `\u` at
    the wrong position and rejected every valid pair.
  * The lexer (`tg3json__set_error`, `sbuf_*`, `str_escape`, `str_fail`,
    `parse_string_raw`; function ids 74-81) now translates. cdiff's new `jstr`
    cases agree between C, MiniC and `Json.parseStringRaw` (29 840 cases,
    0 mismatches). The proofs are next.

- **2026-12-20** -- T4 `tg3json__parse_int64_span` verified:
  * the translator takes the function unchanged (function id 73); no C change.
  * `Json.parseInt64Span` (an optional `-`, then one or more digits whose value
    fits in `int64_t`) is the spec, built on the existing `spanLoop` / `int64Span`.
  * new `GlTF/C/Proofs/T4Int64.lean` proves `parse_int64_span_correct`: for any
    span `[start, end)` inside one object and an 8-byte `*out`, the call is
    UB-free and terminates; it returns 0 with memory unchanged exactly when the
    spec rejects, and otherwise returns 1 having stored the value
    (`INT64_MIN` included) as an `int64_t`. The digit loop is `i64_loop`.
  * cdiff: new `i64span` cases (boundary values, signs, stray bytes, random
    digit runs) compare the C, MiniC and spec results (29 751 cases, 0 mismatches).

- **2026-12-20** -- T3 complete: the arena is verified and the decoding glue is
  stated over it:
  * MiniC gained `Stmt.free` (live, non-metadata block whose length equals the
    size; it is erased) and `Stmt.memcpy` (UB on out-of-bounds or overlap).
    `c2lean.py` maps the arena's allocator callbacks `arena->alloc.alloc` /
    `arena->alloc.free` to `Stmt.alloc` / `Stmt.free` and `memcpy` to
    `Stmt.memcpy`; any other indirect call is still rejected.
  * `tiny_gltf_v3.c`: `tg3__arena_init` split out of `tg3__arena_create`
    (which keeps the allocator selection and stays unverified);
    `tg3__arena_destroy` frees each block with its exact size; block and
    slice pointers are formed with subscripts. The arena functions are
    appended to the translated list (ids 68-72).
  * `GlTF/Arena.lean`: `Arena`, `Arena.init`, `newBlock`, `alloc` (8-byte
    rounding, `maxSingle`, budget and overflow checks, allocator failure),
    `allocMany`. `GlTF/DataUri.lean`: `DataUri.decode` / `mimeOut` for
    `tg3__decode_data_uri`.
  * `T3Arena.lean`: the invariant `ArenaAt m ap A` (struct fields, block
    chain, allocator metadata, freshness, budget accounting) and
    **`arena_init_call`**, **`new_block_call`**, **`arena_alloc_call`**: each
    call refines its spec with no UB, keeps `ArenaAt`, and leaves memory
    outside the arena unchanged (`ArenaFrame`). Caller-facing facts:
    `alloc_region` (the slice is inside its block, offset >= 32 and 8-aligned
    relative to the block), `alloc_fresh_slice`, `alloc_foreign`,
    `ArenaKeep` (bytes already handed out never change),
    `ArenaAt.upd_payload` / `upd_agree` / `upd_foreign`.
  * `T3ArenaOps.lean`: **`strdup_body`** (the slice holds the source bytes
    and a NUL) and **`destroy_body`** (every block, then the struct, is freed;
    nothing else changes).
  * The glue now uses the real arena instead of an assumed allocator:
    **`b64_decode_arena`** (`T3Glue`) and **`decode_data_uri_arena`**
    (`T3DataUriGlue`, result = `DataUri.decode`, media-type buffer =
    `DataUri.mimeOut`, out_len, decoded bytes, frame and `ArenaKeep`). The
    old `allocStep`-based statements are gone.
  * cdiff: `arena` (init, allocations, destroy with checked free sizes) and
    `astr` (strdup, read-back of every copy, destroy) cases; 29653 cases,
    0 mismatches. All new theorems use only propext, Classical.choice and
    Quot.sound.

- **2026-12-20** -- T2 complete: every reporting pass and `tg3__validate_model` verified:
  * `tiny_gltf_v3.c`: `tg3__validate_indices` and `tg3__validate_resources`
    now reuse the verified per-element checks (`tg3__idx_ok`,
    `tg3__opt_idx_ok`, `tg3__buffer_ok`, `tg3__buffer_view_ok`,
    `tg3__ct_ok_for_accessor`, `tg3__sparse_count_ok`, `tg3__range_fits`, ...)
    through small push helpers (`tg3__idx_rep0..4`, `tg3__rep_range`). The
    `do { } while (0)` macros, `tg3__validate_range_in_buffer_view` and the
    u64 overflow helpers are gone. Messages and their order are byte-identical
    to the old code (differential harness, 24,000 random models);
  * `c2lean.py` translates `tg3__validate_indices`, `tg3__validate_resources`,
    `tg3__rep_range` and `tg3__validate_model` (no translator changes needed);
  * new `T2IndicesReport.lean` (`validate_indices_call`),
    `T2ResourcesReport.lean` (`rep_range_call`, `validate_resources_call`) and
    `T2ValidateModel.lean`: **`validate_model_correct`** /
    **`validate_model_call`**: for a parse context whose options encode `o`
    (`OptsAt`) and a model with `ModelLayout`, `tg3__validate_model` runs all
    three reporting passes without UB, terminates, leaves memory unchanged
    and returns exactly `Validate.validate o mo`. All use only `propext`,
    `Classical.choice` and `Quot.sound`;
  * `T2Reporting.lean` (the assumed reporting-call contract) is removed:
    nothing about the reporting passes is assumed any more;
  * cdiff: new `reprange` and `idxrep` cases check the returned value and
    the number of real error-stack pushes (21964 cases, 0 mismatches).

- **2026-12-20** -- T2 reporting: diagnostic sink and verified spec-rule pass:
  * MiniC gains `Stmt.sink args` (`Semantics.lean`): the arguments are
    evaluated (UB in them is UB), the context must be writable, and the
    modelled state is unchanged. `c2lean.py` emits it for statement-level
    calls to `tg3__error_push`/`tg3__error_pushf` only. **Trust boundary**:
    the C implementation of those two functions (message formatting, arena
    copy, error-stack growth) is outside the proof; the sink models that
    they terminate and write only memory the verified core never reads;
  * `c2lean.py` no longer drops `(void)call(...)` statements: they are
    translated as calls (any other `(void)` expression is rejected);
  * `tiny_gltf_v3.c`: the spec reporter no longer uses global message tables
    or a local struct (`tg3__spec_rule_msg` switch, counter threaded through
    `tg3__spec_report`); messages and push order are unchanged, and the unused
    violation count returned by `tg3__validate_spec` is gone;
  * new `GlTF/Report.lean` (push-counter spec) and
    `GlTF/C/Proofs/T2SpecReport.lean`: `rule_msg_call`, `spec_report_call`,
    `validate_spec_correct`, `validate_spec_call`, plus the reusable
    `EvE.call1_congr` (moving an expression call between caller frames);
  * cdiff: new `specrep` cases run `tg3__spec_report` against a real error
    stack and check that the number of pushed entries equals the counter
    increase computed by MiniC and by `Report.specReport` (17026 cases, 0
    mismatches).

- **2026-12-20** -- T4 C-side JSON parser: pointer ordering and `tg3json__skip_ws`:
  * MiniC `evalBin` now evaluates same-block pointer comparisons
    (`ptrRel`, `< <= > >=`; different blocks/null relational is UB), and
    the translator accepts pointer comparisons and pointer `++`
    (translated as one-byte `.field` advance); `tg3json__skip_ws` is now in
    the translated core (id 55);
  * new `GlTF/C/Proofs/T4SkipWs.lean` proves `skip_ws_correct`: starting at
    `p ≤ end` in the same block, the translated function returns the pointer
    after skipping exactly the leading JSON whitespace (`skipWs`), with memory
    unchanged; loop proof by remaining-distance induction;
  * `GlTF/Json.lean` gains `skipWsCount`, `skipWs_eq_drop` and
    `skipWs_length` (skip result is a suffix of length `len - count`).
  * trust boundary: pointer relational semantics is defined only within one
    block; calls compare pointers into the same input buffer.


- **2026-12-20** -- T4 distance transport to Rat:
  * `absDiff_comm`, `rat_natCast_nonneg`, `rat_natCast_pos`,
    `rat_mul_le_mul_right`, `rat_neg_sub` and `rat_natDiv_mul`;
  * `rat_scaled_sub`: `(Q + r/den - m) * den = (Q*den + r) - m*den`;
  * `absRat_natCast_sub`: `absRat (↑a - ↑b) = ↑(absDiff a b)`;
  * `dist_transport`: the Rat distance between the exact decimal
    `(Q + r/den) * P` and a binary64 candidate `m * P` equals
    `absDiff (m*den) (Q*den+r) * (P/den)` for `P > 0`.
  * This connects `roundQuotRem_global_min` directly to `Binary64.toRat`
    distances, which is the core of the nearest-even construction.


- **2026-12-20** -- T4 Nat-to-Rat cast arithmetic:
  * `rat_ofInt_normalize` (`(n : Rat)` is `Rat.normalize n 1`), proved from
    `Rat.normalize_eq`;
  * `rat_natCast_add`, `rat_natCast_mul`, `rat_natCast_sub` (for `b ≤ a`),
    `rat_natCast_one`, `rat_natCast_inj` and `rat_natCast_ne_zero`;
  * this removes the cast barrier for the distance-transport lemmas (the
    core ships no `Nat.cast_*` lemmas at all).


- **2026-12-20** -- T4 absolute value and division:
  * `absRat_inv_pos` and `absRat_div_pos`: for a positive divisor the
    absolute value commutes with inversion and division;
  * these are needed to scale the exact decimal value `mantissa * 10^exp`
    by `2^-1074` (subnormal) and by binade exponents in the distance
    transport.


- **2026-12-20** -- T4 Rat ordered-field primitives:
  * `absRat_of_nonneg`, `absRat_mul_pos` (absolute value commutes with
    multiplication by a positive factor) and `rat_sub_mul`
    (`(a-b)*p = a*p - b*p`);
  * these are the primitives the `roundQuotRem_global_min` result needs to be
    transported from scaled integer distances to Rat distances of
    `Binary64.toRat` values.


- **2026-12-20** -- T4 global nearest-even mantissa:
  * `roundQuotRem_global_min`: the chosen mantissa minimizes
    `|m*den - (q*den+r)|` over *all* `m : Nat`, not just the two neighbours
    (left/right grid points are farther by monotonicity of `absDiff`);
  * this is the exact decision the C bignum path makes after dividing the
    captured decimal integer by the power of ten.


- **2026-12-20** -- T4 `pow2` redefined over `Int` and general `IsRNE` constructions:
  * `pow2 : Int → Rat` is now `twoPow` on `ofNat` and its inverse on
    `negSucc`, with `pow2_add` proven across all four sign cases
    (`pow2_add_ofNat_neg`, `twoPow_inv_mul_inv`);
  * `normal_isRNE`: every positive normal shape
    `(2^52 + mant) * 2^(E-1075)` with `1 ≤ E < 2047`, `mant < 2^52` is
    correctly rounded to `⟨false, E, mant⟩`;
  * `subnormal_isRNE`: every subnormal shape `mant * 2^-1074` is correctly
    rounded to `⟨false, 0, mant⟩`;
  * next: overflow to non-finite, driving the mantissa through
    `roundQuotRem`, and connecting the C bignum path.


- **2026-12-20** -- T4 inverse-of-product primitive:
  * `rat_inv_mul (a b) (a ≠ 0) (b ≠ 0) : a⁻¹ * b⁻¹ = (a*b)⁻¹`, proved from
    `Rat.inv_mul_cancel`/`Rat.mul_inv_cancel` and associativity (the core has
    no division library);
  * an attempted redefinition of `pow2` over `Int` (ofNat/negSucc cases) was
    not completed: the negative-exponent sign cases need further inverse
    algebra, so the old definition was kept to keep the build green.


- **2026-12-20** -- T4 rational power foundation:
  * `twoPow : Nat → Rat` folds `2^n` so that `twoPow_succ` is definitional
    (the core has no `pow_succ`/`pow_add` for monoids);
  * `twoPow_pos`, `twoPow_ne_zero`, `twoPow_add` (positional law);
  * `rat_inv_two_mul`, `rat_two_mul_inv` for the division instances.
  * These are the primitives for `pow2` on negative exponents (subnormal
    values, values below 1) that the general Binary64 construction needs.


- **2026-12-20** -- T4 first Binary64 construction with `IsRNE`:
  * `pow2_zero`, `toRat_exp1075`: for exponent field 1075 (the `[1,2)`
    binade) the exact value of `⟨false, 1075, mant⟩` is
    `(2^52 + mant : Rat)`;
  * `finite_exp1075` and `isRNE_exp1075`: every such value (with
    `mant < 2^52`) is finite and is the correctly rounded binary64 of its own
    exact value -- the first constructed nearest-even `Binary64` proven to
    satisfy `IsRNE`;
  * next: general binades (`pow2` of negative exponents), subnormal fixed
    exponent, overflow, then `roundQuotRem`-driven construction.


- **2026-12-20** -- T4 `roundQuotRem` uniqueness:
  * `roundQuotRem_unique`: any candidate `m ∈ {q, q+1}` at minimal distance
    `min r (den-r)` with even choice on a tie is exactly `roundQuotRem q r den`;
  * together with `roundQuotRem_min`/`roundQuotRem_even_of_tie` this makes the
    nearest-even mantissa decision unique and total.


- **2026-12-20** -- T4 `roundQuotRem` distance minimality:
  * `absDiff a b := |a - b|` with `absDiff_eq_natAbs` (it is `Int.natAbs`
    of the difference);
  * `absDiff_q`/`absDiff_q1` give the distances from `q*den + r` to the two
    candidates; `roundQuotRem_dist` proves the chosen mantissa is at distance
    exactly `min r (den - r)`, and `roundQuotRem_min` proves it is no farther
    than either `q` or `q+1` (ties handled by `roundQuotRem_even_of_tie`);
  * this is the exact nearest-even decision used by the C bignum path.


- **2026-12-20** -- T4 nearest-even mantissa core:
  * `roundQuotRem q r den` implements the bignum rounding decision for
    `q + r/den` (closer neighbour, ties to even);
  * `roundQuotRem_ge`/`roundQuotRem_le` (the result is `q` or `q+1`) and
    `roundQuotRem_even_of_tie` (on `2r = den` the result is even);
  * next: the distance-minimality lemma over the two candidates and the
    construction of the nearest-even `Binary64` (with overflow).


- **2026-12-20** -- T4 `tg3json__hex4` MiniC refinement complete:
  * `T4Hex.lean` now proves `hxIter` (one loop iteration against `hexFold`,
    including the shift/or arithmetic and the three hex-digit ranges),
    `hexLoop_exs` (the 4-iteration invariant: on success the loop yields the
    folded value, on an invalid digit it returns 0 with unchanged memory) and
    `hex4_correct` (top-level refinement: stores the 4-byte value through
    `out` and returns 1, or returns 0 without writing);
  * the generated loop body is now matched definitionally (`hx_loop_eq`), so
    the refinement is about `Gen.tg3json__hex4_loop0` itself;
  * remaining T4 work: the full JSON value parser and the correctly rounded
    binary64 path (`IsRNE`).

- **2026-12-20** -- T4 real-lexeme denotation:
  * `exactValue_eq_decimalValue` (exactValue is `(-1)^neg * mantissa * 10^exp10`),
    `isRNE_of_toRat` (a finite binary64 is correctly rounded for its own
    value) and `isRNE_of_exactValue_eq`;
  * `decimalValue_neg` and `exactValue_neg`: flipping the lexeme sign negates
    its exact value;
  * `NumberLexeme.RealDenotes n x := n.isIntLexeme = false ∧ IsRNE n.exactValue x`,
    and `realDenotes_neg`: the sign-flipped lexeme denotes the sign-flipped
    (correctly rounded) binary64 via `IsRNE_neg`.
  * remaining T4 number work: prove `IsRNE` is realised/determined by the
    C bignum rounding path for arbitrary decimals.


- **2026-12-20** -- T4 `IsRNE_neg`:
  * `add_neg_neg`, `neg_sub''`/`neg_sub'` rational arithmetic helpers;
  * `IsRNE_neg`: if `x` is the correctly rounded (nearest-even) binary64 of
    `q`, then the sign-flipped `x` is the correctly rounded binary64 of `-q`
    (absolute value is sign-symmetric and the even-mantissa tie rule is
    unchanged by sign flipping);
  * this is the sign bridge a real JSON lexeme needs: the C parser applies
    the sign after parsing the magnitude.


- **2026-12-20** -- T4 binary64 sign lemmas:
  * `absRat_neg` (absolute value is sign-symmetric, via `not_lt_of_lt_rat`)
    and `Binary64.toRat_neg`: negating the sign bit negates the exact value;
  * these are the prerequisites for the real-lexeme `IsRNE` bridge
    (rounding of `-q` is the negation of rounding `q`).


- **2026-12-20** -- T4 `tg3json__hex4` loop shape stabilised:
  * `hxBody`/`hxStep` are now projections of `Gen.tg3json__hex4_loop0`
    with a cheap `hx_loop_eq` (the explicit copy made `rfl`/`congr`
    expensive); `T4Hex` builds quickly again;
  * the i32 arithmetic helpers (`evalSubC`, `evalAddC`,
    `evalCast_u32_i32_small`, `evalBin_shl_u32_4`, `evalCast_i32_u8`,
    `or_mul16`) and the C-range/`hexVal` correspondence
    (`hexVal_range`, `hexVal_none`) are in place for the loop invariant;
  * next: `hxIter` (one iteration), `hexLoop_exs` (4-iteration invariant)
    and `hex4_correct` (top-level refinement).


- **2026-12-20** -- T4 exact-value/rounding bridge and first C-side JSON function:
  * `pow10_zero`, `decimalValue_zero_exp`;
  * `exactValue_int`: for an integer lexeme (`intValue = some i`) the exact
    rational value is the integer `i`; `isRNE_zero`;
  * the `hexFold` specification of `tg3json__hex4` with `hexFold_append`,
    `hex4_eq_hexFold`, `hexFold_lt_pow` (positional value stays below
    `16^len`) and `hexFold_digits` (success implies every consumed byte is a
    hex digit);
  * `tg3json__hex4` is now translated into the verified core (function id
    54, appended so existing ids are unchanged); its MiniC refinement proof
    is the next T4 step.


- **2026-12-20** -- T4 lexeme value lemmas:
  * `digitsToNat_append` (digit-run concatenation is positional);
  * `mantissa_eq` (`mantissa` is the concatenated digit value of integer and
    fraction digits);
  * `intValue_spec`: a successful integer-span conversion is exactly the
    signed digit value, completing `int64Span_value` at the lexeme level.


- **2026-12-20** -- T4 number-grammar well-formedness:
  * `parseExp`/`parseFracExp` decomposed into `expAfterSign`/`fracAfter`
    (no hidden `let`, matching the C control flow);
  * `takeDigits_all`, `parseExp_spec`, `fracAfter_spec`, `parseFracExp_spec`
    (optional fraction/exponent runs are non-empty and all decimal digits);
  * `NumberLexeme.WellFormed` (non-empty integer digits, no leading zero
    except `0`, digit-only fraction/exponent) and `parseNumber_wellFormed`:
    any accepted number lexeme is well formed.


- **2026-12-20** -- T4 integer-span exactness:
  * `digitsToNat` now folds most-significant digit first and is proven correct
    for the C overflow-guarded span loop;
  * `spanLoop_digits` (a successful span consumes only decimal digits) and
    `spanLoop_value` (`v = acc * 10^len + digits`);
  * `int64Span_value`: on success the result is exactly the signed decimal
    value of the digits (including the `INT64_MIN` special case), complementing
    `int64Span_bounds`.


- **2026-12-20** — T3 `tg3__decode_data_uri` complete path coverage:
  * added `decode_data_uri_correct`, a single theorem covering every path of
    the translated function for the actual allocator outcome: allocation
    failure (null return, `*out_len = 0`), parse failure (null return,
    `*out_len = 0`), and successful parse with the MIME-copy contract
    (skipped or active) composed with the verified `tg3__b64_decode` tail;
  * the success branch is stated as `B64TailContract`, which records the
    exact outcome, allocator result, decoded block/length and final memory in
    all three tail branches (empty input, allocation failure, allocation
    success);
  * `decode_data_uri_ok_compose`/`decode_data_uri_body_ok_shape` reconstruct
    the full translated body from allocation, parse and post-parse pieces.

- **2026-12-19** — T4 JSON specification foundation:
  * new `GlTF/Json.lean` with the JSON value tree (`Value`: null/bool/int/
    real/string/array/object, mirroring `tg3json_value`);
  * byte-level grammar: whitespace (`skipWs`), maximal digit runs
    (`takeDigits`, with append and all-digit lemmas), hex escapes (`hex4`,
    proven `< 65536`), UTF-8 encoding of code points (`utf8Encode`, proven
    non-empty for `cp ≤ 0x10FFFF` and at most 4 bytes);
  * string decoding `stringLoop`/`parseStringRaw` (escapes, `\uXXXX`,
    surrogate pairs, UTF-8 output) and the number grammar
    `parseNumber` (`-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?`) with
    `NumberLexeme.mantissa`, `exp10`, `exactValue`, `intValue`;
  * integer span conversion `int64Span` mirroring C's overflow guard, with
    `int64Span_bounds` (always inside `int64`);
  * exact binary64 model: `Binary64.toRat`, finiteness, and the
    round-to-nearest-ties-to-even relation `IsRNE` with `isRNE_exact`;
    `decimalValue` is the exact rational denoted by a literal.
  * trust boundary: `IsRNE` is the specification the C bignum/rounding path
    must be proven against; no C refinement is claimed yet.

- **2026-12-19** — T3 `tg3__decode_data_uri` composition:
  * added `decode_data_uri_body_ok_shape` (the translated body as
    alloc → null-check → parse call → parse-check → MIME block → b64 tail);
  * `decode_data_uri_prefix_ok` composes the successful allocation, the
    non-null branch, the `tg3__parse_data_uri` call (via
    `parse_data_uri_ptr_correct`) and the parsed branch;
  * `decode_data_uri_ok_mime_skip` / `decode_data_uri_ok_mime_active` refine
    the MIME block (skipped when `out_mime` is null or `cap = 0`; otherwise
    `strlen`/clamp/copy/NUL via `decode_data_uri_mime_copy` and `duLoop_exs`)
    followed by the `tg3__b64_decode` tail (`decode_data_uri_b64_tail_cases`);
  * `decode_data_uri_ok_mime` dispatches on `cap = 0`, and
    `decode_data_uri_ok_compose` rebuilds the whole translated body from the
    allocation/parse/branch pieces;
  * remaining: package the alloc-failure and parse-failure branches with
    these into one top-level refinement statement, then T4.

- **2026-12-19** — T3 `tg3__decode_data_uri` MIME copy and `b64_decode` tail:
  * proved the generated MIME-copy loop (`duLoop_exs`) and the full MIME-copy
    block (`decode_data_uri_mime_copy`): `strlen` on `dr->mime_type`, clamp
    to `out_mime_cap - 1`, bytewise copy with distinct source/destination
    blocks, and NUL termination;
  * added `parseResultBlock_ok_slices` (exact pointer, data-length, and
    NUL-terminated MIME slices of the parse result) plus `parseDataUri_ok_props`
    and pointer/u64 load helpers;
  * proved the `tg3__b64_decode` call tail in all three allocator branches:
    `decode_data_uri_b64_empty`, `decode_data_uri_b64_alloc_fail`,
    `decode_data_uri_b64_alloc_ok`, and the exhaustive combined relation
    `decode_data_uri_b64_tail_cases`;
  * remaining: compose the post-parse MIME/b64 tail with the translation of
    `tg3__decode_data_uri`, then T4.

- **2026-12-19** — T3 `tg3__decode_data_uri` parse-failure branch:
  * added `decode_data_uri_parse_fail`: allocation succeeds, the
    `tg3__parse_data_uri` call is refined via `parse_data_uri_ptr_correct`,
    and when its outcome `.code = 0` the wrapper stores `*out_len = 0` and
    returns null with the exact post-parse/post-store memory;
  * added frame-locals helpers and pointer/null truth lemmas;
  * remaining: MIME-copy loop and successful parse+`b64_decode` tail.

- **2026-12-19** — T3 `tg3__decode_data_uri` glue progress:
  * new `GlTF/C/Proofs/T3DataUriGlue.lean` models the generated body shape
    (`decode_data_uri_body_eq`), proves `firstZero`/`strlenFrom` lemmas for
    the NUL-terminated MIME buffer, and proves the allocation-failure branch
    `decode_data_uri_alloc_fail` (return null, store `*out_len = 0`, memory
    and locals exact);
  * remaining: parse-failure branch, MIME copy loop, and the successful
    `parse_data_uri` + `b64_decode` tail.

- **2026-12-19** — T3 `tg3__decode_data_uri` translatable:
  * refactored `tg3__decode_data_uri` to allocate the `tg3__data_uri_result`
    record from the arena (removing the unsupported local struct/address-of
    pattern), hoist `tg3__parse_data_uri` and `tg3__b64_decode` into
    statement-level calls, and copy the MIME bytes with an explicit loop
    instead of `memcpy`;
  * `c2lean.py` now translates `sizeof` expressions, builtin calls in
    assignments (e.g. `strlen`), and `tg3__arena_alloc` into `.alloc`;
  * `tg3__decode_data_uri` is now in the translated core (id 53); the
    refinement proof remains to be written.

- **2026-12-19** — T3 `tg3__b64_decode` glue refinement:
  * refactored `tg3__b64_decode` to hoist the memory-writing
    `tg3__b64_decode_into` call into a statement-level call before storing
    `*out_len` (behaviour unchanged, avoids a read-only expression call);
  * new `GlTF/C/Proofs/T3Glue.lean` proves `b64_decode_empty_correct`,
    `b64_decode_alloc_fail_correct`, and `b64_decode_alloc_ok_correct`:
    empty input writes `out_len = 0` and returns null, allocation failure
    leaves the allocator memory and returns null with `out_len = 0`, and
    successful allocation writes the decoded bytes (via `decode_trimPad`,
    `decode_fits`) and `out_len = decode length` and returns the fresh block;
  * added the generic `exs_alloc` bridge between `EvE`/`Alloc.allocStep`
    and `ExS`, plus allocator block-preservation lemmas;
  * next: T3 `tg3__decode_data_uri` and then T4.

- **2026-12-19** — constrained allocation in MiniC and translator:
  * MiniC gains `Stmt.alloc` with deterministic constrained allocation over a
    reserved metadata block (fresh id, remaining budget, explicit failure and
    unchanged-memory failure path), and the `Frame` rule handles its
    destination local;
  * `GlTF/C/Alloc.lean` now proves `allocStep_success` /
    `allocStep_failure`, connecting the executable semantics to the abstract
    allocator contracts (freshness, id bound, zero-filled size, failure
    leaves memory unchanged);
  * `c2lean.py` recognises `tg3__arena_alloc` assignments as `.alloc`, adds
    `NullToPointer`, and now translates `tg3__b64_decode` (id 52) using the
    allocation primitive; `Gen.lean` regenerated and all existing proofs still
    build;
  * next: T3 glue refinement for `tg3__b64_decode` and `tg3__decode_data_uri`.

- **2026-12-19** — shared allocator/arena model:
  * new `GlTF/C/Alloc.lean` defines abstract allocation, free, and realloc
    relations over MiniC `Mem` (`AllocValid`, `FreeValid`, `ReallocValid`),
    with lemmas for freshness, zero-initialised block length, block erasure,
    double-free rejection, realloc length/prefix preservation, and
    preservation of all other blocks;
  * adds abstract `ArenaState`/`ArenaBlock` invariants and
    `ArenaAllocValid` recording capacity/budget bookkeeping and the aligned
    `off + align8 size ≤ cap` bound for successful arena allocations, plus
    failure-unchanged contracts;
  * next: connect the translator and MiniC semantics to these allocation
    contracts and verify the T3 `tg3__b64_decode` / `tg3__decode_data_uri`
    glue.

- **2026-12-19** — T2 reporting wrapper contract:
  * `tg3__validate_model` now computes the verified verdict before running the
    diagnostic-reporting passes;
  * new `GlTF/C/Proofs/T2Reporting.lean` models the wrapper shape in MiniC and
    proves `validate_model_wrapper_correct`: once the verdict is stored in a
    caller local, arbitrary terminating reporting calls that may change memory
    (but not caller locals, as guaranteed by statement-call semantics) cannot
    change the returned code.  The pure code call is supplied as a hypothesis,
    discharged for `Gen.prog` by `validate_code_correct_layout;` the three
    reporting bodies remain the explicit trusted contract;
  * T2 is complete modulo that documented reporting-call contract.

- **2026-12-19** — T2 validator layout composition:
  * new `GlTF/C/Proofs/T2ModelLayout.lean` bundles `SpecModelLayout` with the
    existing index/range array layouts into `ModelLayout`;
  * `indices_ok_call` and `ranges_ok_call` derive the remaining two call facts
    from `ModelLayout`, and `validate_code_correct_layout` proves
    `tg3__validate_code` returns exactly `Code.toC (Validate.validate o mo)`
    from one model layout (no predicate call or mask-call hypotheses);
  * remaining T2 item: reporting-pass wrapper (`tg3__validate_model`).

- **2026-12-19** — T2 mask calls discharged from layouts:
  * all eleven `tg3__spec_*_mask` refinements (`buffer`, `skin`,
    `buffer_view`, `sampler`, `light`, `camera`, `accessor`, `material`,
    `mesh`, `animation`, `model`) are now stated for an arbitrary element
    offset `q` and arbitrary `ro` flag (same tests, no behaviour change);
  * `varLoad`, the string-field helpers, `factorLoop_exs`, `meshLoop_exs`,
    `animLoop_exs`, and the model-mask helpers were generalised to match;
  * new `GlTF/C/Proofs/T2SpecCalls.lean` adds per-array layout relations
    (`BufMaskArrayAt`, `BVSpecArrayAt`, `AccMaskArrayAt`,
    `SamplerMaskArrayAt`, `SkinMaskArrayAt`, `LightMaskArrayAt`,
    `CamMaskArrayAt`, `MatMaskArrayAt`, `MeshMaskArrayAt`,
    `AnimMaskArrayAt`, `ModelMaskAt`), the generic bridge
    `maskCallsAt_of`, the per-array `*_mask_calls` facts, and the bundled
    `SpecModelLayout`; `spec_ok_correct_layout` and `spec_ok_call` now derive
    `spec_ok`'s verdict directly from real memory layout, and
    `validate_code_correct_spec_layout` consumes it without any mask-call
    hypothesis;
  * remaining T2 composition: bundle the existing indices/ranges layouts into
    the same model-layout record.

- **2026-12-19** — T2 indices composed, T3 trim, T2 verdicts:
  * **`indices_ok_correct`** (`GlTF/C/Proofs/T2IndicesOk.lean`): the whole
    `tg3__indices_ok` body returns `1` iff `Validate.indicesOk`, leaving memory
    unchanged. It chains the default-scene precheck and the 13 top-level loop
    refinements with `chk_seq`/`idx_chain`; the count locals 3–6 survive each
    loop by the new syntactic frame rule **`ExS.frame`** (`GlTF/C/Frame.lean`:
    a statement that never assigns local `j` preserves it).
  * `tg3__b64_decode`'s padding loop was split into the translatable
    `tg3__b64_trim_len`; **`b64_trim_len_correct`** refines it against the new
    `B64.trimLenFrom`/`B64.trimPad`. Spec facts **`decode_trimPad`** (padding
    does not change the decoded bytes) and **`decode_fits`** (decoded output
    ≤ `decodedLen` of the trimmed length) show the arena buffer of
    `decodedLen + 1` bytes never truncates (`GlTF/C/Proofs/T3Trim.lean`).
  * New pure verdict functions `tg3__spec_ok` (all masks zero) and
    `tg3__validate_code` (first failing rule class); `tg3__validate_model` now
    returns `tg3__validate_code` and runs the reporting passes only for
    diagnostics (all 28 mask bits have messages, so the code is unchanged).
    **`validate_code_correct`** (↔ `Validate.validate`) and
    **`spec_ok_correct`** (↔ `Validate.specOk`, via the generic
    `maskLoop_exs`) are in `GlTF/C/Proofs/T2Verdict.lean`; `evCall1` turns
    `indices_ok_correct` / `ranges_ok_correct` / `spec_ok_correct` into the
    call facts `validate_code_correct` consumes. `spec_ok_correct` takes the
    per-element mask calls as hypotheses (`MaskCallsAt`): the existing mask
    theorems are stated at offset 0 and non-read-only, and their
    generalisation to array elements in read-only call mode is still open.
  * `tools/cdiff.py` gained `b64trim` cases (11 900 cases, 0 mismatches).

- **2026-12-18** — T2 indices, stage 30: proved
  **`indices_default_check_exs`** for the top-level `tg3__indices_ok`
  default-scene precheck, leaving state unchanged and returning normal iff
  `validOptIdx m.defaultScene m.scenes.length`.

- **2026-12-17** — T2 indices, stage 29: proved
  **`indices_loop4_mixed_exs`** using `loop_exs_gen_cont`, covering mixed
  non-null/null target slot lists (null slots take `.cont`; non-null slots run
  loop3), with full outer locals frame preservation. Loop 4 is now complete
  for all-non-null, mixed, all-null, and null-targets zero-count layouts.

- **2026-12-16** — T2 indices, stage 28: proved
  **`indices_loop4_slotnull_exs`** for the loop-4 all-null-target-slot path
  (targets pointer non-null, every slot null, empty target lists; body takes
  `.cont` each iteration via `loop_exs_gen_cont`). Together with
  `indices_loop4_exs` (all-non-null) and `indices_loop4_nullptr_exs`
  (null targets pointer / count 0), loop 4 now covers the all-non-null, all-null
  slot, and targetless cases; mixed non-null/null slot lists remain.

- **2026-12-15** — T2 indices, stage 27: proved **`indices_loop4_nullptr_exs`**
  for the targetless-primitive loop-4 path (null targets pointer, count 0, zero
  iterations).

- **2026-12-14** — T2 indices, stage 26: added null-pointer helpers
  (`evLoadPtrIndexNull`, `evLnotPtrFalse`, `evLnotNullTrue`) and the
  `TargetSlot` relation for the loop 4 null/`continue` path.

- **2026-12-13** — T2 indices, stage 25: added `MeshIdxArrayAt` and proved
  **`indices_loop6_exs`** for the mesh outer loop (primitive loop5 with full
  outer frame preservation). All 25 loops now have refinement proofs (loop 4
  currently covers the non-null targets/counts path). Next: loop 4
  null/continue path and the `tg3__indices_ok` composition.

- **2026-12-12** — T2 indices, stage 24: exposed the outer locals frame from
  `indices_loop5_exs` (locals other than 2/9/10/11/12/13 preserved), enabling
  the mesh outer loop `indices_loop6_exs` to compose it.

- **2026-12-11** — T2 indices, stage 23: proved **`indices_loop5_exs`**, **`indices_loop6_exs`** for
  the primitive loop (indices/material optional checks, attribute loop2, target
  loop4 with outer local/frame preservation). Remaining: loop 6, loop 4
  null/continue path, and the `tg3__indices_ok` composition.

- **2026-12-10** — T2 indices, stage 22: added `PrimAttrValues`,
  `PrimTargetValues`, and `PrimitiveArrayAt` layout relation (primitive
  material/indices fields, attribute array, target pointer/count arrays and
  nested target layouts) as groundwork for `indices_loop5_exs`.

- **2026-12-09** — T2 indices, stage 21: exposed the locals frame from
  `indices_loop4_exs` (locals other than 11/12/13 preserved) so the mesh and
  primitive outer loops can compose it. Remaining: loop 4 null/continue path,
  loops 5–6 and the `tg3__indices_ok` composition.

- **2026-12-08** — T2 indices, stage 20: exposed locals/ro frames from
  `indices_loop2_exs` and added `loop_exs_gen_cont` (loop refinement with
  `.normal`/`.cont` body outcomes) for the remaining target null/`continue`
  path.

- **2026-12-07** — T2 indices, stage 19: added `U32ArrayAt` and proved
  **`indices_loop4_exs`**, **`indices_loop5_exs`** for the primitive-target loop (target pointer array
  + counts array + loop3; currently the all-non-null targets/counts path).
  Remaining: loop 4 null/continue path, loops 5–6 and the `tg3__indices_ok`
  composition.

- **2026-12-06** — T2 indices, stage 18: added `evLoadPtrIndex` and proved
  **`indices_loop3_exs`**, **`indices_loop4_exs`** for the primitive-target attribute loop (two-level
  pointer array + target attribute array). Remaining: loops 4–6 and the
  `tg3__indices_ok` composition.

- **2026-12-05** — T2 indices, stage 17: proved **`indices_loop3_exs`**, **`indices_loop9_exs`** for
  the node outer loop (five optional index checks + children/lods inner loops
  with frame/ro preservation). Remaining: loops 3–6 and the `tg3__indices_ok`
  composition.

- **2026-12-04** — T2 indices, stage 16: added `NodeIdxArrayAt` layout
  relation (mesh/skin/camera/light/emitter fields, children/lods arrays) as
  groundwork for `indices_loop9_exs`. Remaining: loops 3–6, 9 and the
  `tg3__indices_ok` composition.

- **2026-12-03** — T2 indices, stage 15: added `List.all_and`,
  `AnimationIdxArrayAt`, and proved **`indices_loop9_exs`**, **`indices_loop16_exs`** for the animation
  outer loop (channels + samplers inner loops with frame/ro preservation).
  Remaining: loop 4 null/continue path and the `tg3__indices_ok` composition.

- **2026-12-02** — T2 indices, stage 14: proved **`indices_loop14_exs`** for
  the animation-channel inner loop (sampler `validIdx` + targetNode
  `validOptIdx` checks with frame/ro preservation). Remaining: loops 3–6, 9,
  16 and the `tg3__indices_ok` composition.

- **2026-12-01** — T2 indices, stage 13: added `idxCheckSkip` /
  `idxCheckRet`, `okRange_all2`, and proved **`indices_loop14_exs`**, **`indices_loop15_exs`**, **`indices_loop16_exs`** for the
  animation-sampler inner loop (input/output `validIdx` checks with frame/ro
  preservation). Remaining: loops 3–6, 9, 14, 16 and the `tg3__indices_ok`
  composition.

- **2026-11-30** — T2 indices, stage 12: added `optCheckSkip` / `optCheckRet`
  and proved **`indices_loop15_exs`**, **`indices_loop21_exs`** for the material outer loop (five optional
  texture indices + lods inner loop). Remaining: loops 3–6, 9, 14–16 and the
  `tg3__indices_ok` composition.

- **2026-11-29** — T2 indices, stage 11: added `SceneIdxArrayAt` and proved
  **`indices_loop19_exs`** for the scene outer loop (nodes + audioEmitters
  inner loops with outer local/ro preservation). Remaining: loops 3–6, 9,
  14–16, 21 and the `tg3__indices_ok` composition.

- **2026-11-28** — T2 indices, stage 10: exposed locals/ro frames from
  `indices_loop20_exs` and added `MaterialIdxArrayAt` layout relation for the
  material outer loop.

- **2026-11-27** — T2 indices, stage 9: exposed locals/ro frames from
  `indices_loop7_exs`, `indices_loop8_exs`, `indices_loop17_exs` and
  `indices_loop18_exs` (needed by the remaining node/scene outer loops).

- **2026-11-26** — T2 indices, stage 8: exposed the ro frame from
  `indices_loop12_exs` and proved **`indices_loop13_exs`** for the skin outer
  loop (inverseBindMatrices/skeleton `validOptIdx` checks plus the inner
  joints loop, preserving outer locals and ro). Remaining: loops 3–6, 9,
  14–16, 19, 21 and the `tg3__indices_ok` composition.

- **2026-11-25** — T2 indices, stage 7: extended the local loop frame with
  read-only flag preservation (`st'.ro = ro`) in `local_array_loop_exs`, for
  composing outer loops around inner loops.

- **2026-11-24** — T2 indices, stage 6: strengthened
  `local_array_loop_exs` with a frame clause (all locals other than the loop
  counter are preserved) and exposed that frame from `indices_loop12_exs`,
  preparing the outer loop compositions (skin/scene/node/material/animation)
  that run inner loops and must retain outer locals.

- **2026-11-23** — T2 indices, stage 5: added `TextureIdxArrayAt` and proved
  `indices_loop10_exs` (texture source/sampler indices with both
  `validOptIdx` checks). Remaining: loops 3–6, 9, 13–16, 19, 21 and the
  `tg3__indices_ok` composition.

- **2026-11-22** — T2 indices, stage 4: proved the local-pointer single-field
  loops `indices_loop7_exs` (node children), `indices_loop8_exs` (node LODs),
  `indices_loop12_exs` (skin joints), `indices_loop17_exs` (scene nodes),
  `indices_loop18_exs` (scene audio emitters) and `indices_loop20_exs`
  (material LODs). Remaining: loops 3–6, 9, 10, 13–16, 19, 21 and the
  `tg3__indices_ok` composition.

- **2026-11-21** — T2 indices, stage 3: added the local-base generic array
  loop refinement `local_array_loop_exs` (arbitrary fixed-local invariant `Fix`,
  base pointer local and counter local) and proved `indices_loop2_exs` for
  primitive attribute indices (`tg3__indices_ok_loop2`). Remaining: loops
  3–10, 12–21 and the `tg3__indices_ok` composition.

- **2026-11-20** — T2 indices, stage 2: added `I32FieldArrayAt` and the
  generic single-field array-loop refinement `idx_array_loop_exs` (plus the
  direct-indexed load helper `evLoadI32IndexDirect`) in
  `formal/GlTF/C/Proofs/T2Indices.lean`, and used them to prove
  `indices_loop11_exs` (images), `indices_loop22_exs` (audioSources),
  `indices_loop23_exs` (audioEmitters) and `indices_loop24_exs`
  (thumbnails). Remaining: loops 2–10 and 12–21, then the
  `tg3__indices_ok` composition.

- **2026-11-19** — T2 indices, stage 1: new module
  `formal/GlTF/C/Proofs/T2Indices.lean` with ro-generalized `idx_ok_correct` /
  `opt_idx_ok_correct` call wrappers (`evCallIdxOk`, `evCallOptIdxOk`), the
  generic range-all predicate `okRange` and `okRange_all`, a general
  invariant-based loop refinement `loop_exs_gen`, the generic counter
  increment `incStmt` / `incStep_exs`, indexed field-load helpers
  (`evLoadI32IndexField`, `evLoadU32IndexField`), and proven
  `indices_loop0_exs` (bufferViews) and `indices_loop1_exs`
  (`accessorIdxOk` over accessors, including the sparse gate and both sparse
  bufferView index checks). Remaining: loops 2–24 and the `tg3__indices_ok`
  composition.

- **2026-11-18** — T2 ranges, stage 3: proved the three validation loops
  (`ranges_loop0_exs`, `ranges_loop1_exs`, `ranges_loop2_exs`) for
  `tg3__ranges_ok_loop0/1/2` (each calls the corresponding validated helper
  `tg3__buffer_ok`, `tg3__buffer_view_ok`, `tg3__accessor_ok`) and composed
  them into `ranges_ok_correct`: from a model pointer plus the `BufArrayAt` /
  `BVArrayAt` / `AccArrayAt` layout relations, `tg3__ranges_ok.body` returns
  `1` iff `Validate.rangesOk` holds (and otherwise `0`), preserving memory and
  local 0. Added the call wrappers `evCallBufferOk`,
  `evCallBufferViewOk`, `evCallAccessorOk` and the loop step lemma
  `rangeLoopStep_exs`. Remaining: `tg3__b64_decode`, `tg3__decode_data_uri`,
  `tg3__indices_ok`, `tg3__spec_report`, `tg3__validate_model`.

- **2026-11-17** — T2 ranges, stage 2: further split the accessor checks in
  `tiny_gltf_v3.c` into pure scalar helpers (`tg3__accessor_span_ok`,
  `tg3__sparse_count_ok`, `tg3__sparse_indices_ok`, `tg3__sparse_values_ok`),
  regenerated `Gen.lean`, and proved their refinements plus read-only
  generalized `ct_ok_for_accessor_correct_ro` /
  `ct_ok_for_sparse_index_correct_ro` and call wrappers
  (`evCallCtAccessor`, `evCallCtSparse`, `evCallComponentSizeExpr`,
  `evCallNumComponentsExpr`, `exsCallComponentSizeDst`,
  `exsCallNumComponentsDst`) and the `BVArrayAt` layout relation in
  `formal/GlTF/C/Proofs/T2Ranges.lean`. `sparse_count_ok_correct`,
  `sparse_values_ok_correct` and `sparse_indices_ok_correct` cover the sparse
  count range, u64 product overflow checks, and `range_fits` calls. Added the
  `spanCalc`/`accessorSpanSpec` definitions plus the `spanTail_fail_exs` /
  `spanTail_ok_exs` and `spanTailCall_exs` lemmas for the last-element
  overflow check, span addition, and the final `range_fits` call, and proved
  `accessor_span_ok_correct` for `tg3__accessor_span_ok` (stride/element
  ordering, zero-count path, `count - 1` overflow check, span calculation and
  final `range_fits`), the `evCallSpanOk` call wrapper, and
  `accessor_bv_ok_correct` for `tg3__accessor_bv_ok` (bufferView index check,
  element size multiplication, byteStride fallback, span call, and
  `Validate.accessorBVOk`), the `evCallSparseCount/Indices/Values` wrappers,
  `accessorSparseSpec`/`accessorSparseSpec_eq`,
  `accessor_sparse_ok_correct` for `tg3__accessor_sparse_ok` (isSparse gate,
  sparse count/type checks, indices and values bufferView checks, component
  size call, and `Validate.sparseOk`), the component-size/num-components
  positivity bound lemmas, the `evCallAccessorBvOk`/`evCallAccessorSparseOk`
  wrappers, and `accessor_ok_correct` for `tg3__accessor_ok` (CT validation,
  size positivity, element multiplication, BV and sparse calls, and
  `Validate.accessorOk`). Remaining: the three validation loops and
  `ranges_ok_correct`.

- **2026-11-16** — T2 ranges, stage 1: split `tg3__ranges_ok` into translatable
  helpers (`tg3__buffer_ok`, `tg3__buffer_view_ok`, `tg3__accessor_bv_ok`,
  `tg3__accessor_sparse_ok`, `tg3__accessor_ok`) while preserving the verdict,
  regenerated `Gen.lean`, and added `GlTF/C/Proofs/T2Ranges.lean` with the
  memory-layout helpers (`BufArrayAt`, field/array-index loaders) and proven
  `buffer_ok_correct` + `buffer_view_ok_correct` against
  `Validate.bufferOk` / `Validate.bufferViewOk` (including the signed
  `bv.buffer` index and `bufSize` selection). Remaining: accessor helpers,
  the three validation loops, and `Validate.rangesOk`.

- **2026-11-15** — T3: `B64.parseDataUri` specification and the
  `tg3__parse_data_uri` refinement (`formal/GlTF/B64.lean`,
  `formal/GlTF/C/Proofs/T3Data.lean`). The spec describes the outcome
  (`failStart`, `failNoSemi`, `failBase64 mime`, or `ok mime dataStart
  dataLen`), the clamped media-type bytes, and the `base64,` marker check.
  `tg3__parse_data_uri` was made translator-friendly (index-based scan and
  explicit byte copy; byte-identical behaviour, same tests) and `Gen.lean` was
  regenerated. `parse_data_uri_ptr_correct` and
  `parse_data_uri_null_correct` prove the refinement: prefix/null/short
  short-circuits, the `;` scan loop (`parseSemiLoop_exs`), the media-type copy
  loop with the 63-byte clamp (`parseMimeLoop_exs`), the terminating NUL
  write, the `base64,` marker `memcmp` and the `data_start`/`data_len` field
  stores, with the final result block described by `parseResultBlock`.

- **2026-11-14** — T3: `tg3_is_data_uri_correct` split into
  `is_data_uri_ptr_correct` / `is_data_uri_null_correct`
  (`formal/GlTF/C/Proofs/T3Data.lean`), refining `tg3_is_data_uri` against the
  new `B64.isDataUri` specification (also reused by the differential-test
  harness). The proof covers null-pointer and short-length short-circuits, the
  `"data:"` literal block, `memcmpAt` zero-iff-prefix, and the result
  boolean conversion.

- **2026-11-13** — T3: `b64_decode_into_correct` refines
  `tg3__b64_decode_into` against `GlTF.B64.decode`: the per-character stream
  invariant ties the C locals (`i`, `j`, `accum`, `bits`) and the output block
  `splice` to `B64.step`/`foldl`, covering invalid characters (`continue`),
  unshifted accumulator updates, byte emission when `bits >= 8`, the
  `j < out_cap` clamp (stores skipped once full) and the final return value.
  Added the supporting exactness lemmas for the `u8`/`i8`/`i32`/`u32`/`u64`
  casts and arithmetic, `store_byte`/`splice_append` memory update, and the
  loop induction lemma `b64Loop_exs`.

- **2026-11-12** — T3: `accessor_byte_stride_correct` refines
  `tg3_accessor_byte_stride` against the new `GlTF.accessorByteStride`
  specification. Added block/field encodings for the accessor and optional
  bufferView, `ExS.call_dst` refinements for `tg3_component_size` /
  `tg3_num_components`, the nullable-pointer and stride-short-circuit
  conditions, negative-component checks, and the `componentSize` /
  `numComponents` case/bounds lemmas (`compSize_cases`, `numComp_cases`,
  `compNum_mul_eq`, `evalBin_mul_comp_num`).

- **2026-11-11** — spec-mask refinement proofs for the remaining simple masks in
  `GlTF/C/Proofs/T2Spec.lean`: `sampler_mask_correct`,
  `buffer_view_mask_correct`, `light_mask_correct`, `camera_mask_correct` and
  `accessor_mask_correct` (each with its `*_toNat` bridge to `Validate.*Mask`),
  including the offset-generalized `varLoadAt`/`strEqCstrPtrAt` helpers, the
  `F64` comparison bridges to `GlTF.C.Semantics.f64IsNaN`/`f64Key`, the
  struct-relative string literals at memory block 4096, and the int32/u64
  bridge lemmas (`int32_pos_toInt_toNat`, `evalBin_mod_u64`,
  `evCastI32ToU64Pos`, `minMaxBadN`, `alignCond_eq`, `evCallNumComponents`,
  `evCallComponentSize`). `material_mask_correct` was added on top of that:
  `tg3__unit_interval` refinement (`unit_interval_correct`,
  `evCallUnitInterval`), indexed f64 loads (`evLoadF64IdxAt`), repeated-bit
  flag accumulation (`exs_set_flag_or`), the finite `for`-loop lemma
  `factorLoop_exs` for the base-colour and emissive factor loops
  (`factorLoopStmt`), and the alpha-mode / cutoff / scalar-factor / texcoord
  checks. `mesh_mask_correct` followed: `evBadModeCond` (mode ≠ -1 and
  0 ≤ mode ≤ 6), primitive-array pointer/index loads (`evLoadPtrAt`,
  `evLoadModeAt`) and the primitives loop lemma `meshLoop_exs` (variable bound
  read from the struct, per-iteration mode load, `exs_set_flag_or` for bit 1).
  `animation_mask_correct` followed: the two indexed string loops share one
  generic induction lemma `animLoop_exs` (variable bound read from the struct,
  element pointer + nested field offsets, per-element string path load, bit
  accumulation via `exs_set_flag_or`, `factorStep_exs` counter update), with
  `evAnimPtr1`/`evAnimPtr2`, `evStrNeVar` and the condition evaluators
  `animPathCond_evE` / `animInterpCond_evE` for the five target-path names and
  the interpolation names.
  `model_mask_correct` completed the mask set: `tg3__str_eq` was generalized to
  arbitrary read-only mode (`str_eq_at_correct`, `evStrEqCallAt`, generalized
  `str_eq_correct`/`ev_str_*` in `T2Masks`), followed by the inner scan
  `modelInner_exs` (nested string-equality call, `found` flag, early break),
  the outer required-extension loop `modelOuter_exs` (`prefixBad`,
  `any_decide_eq_contains`, `exs_set_flag_or` for bit 0) and
  `model_mask_correct`. All `tg3__spec_*_mask` functions are now proven
  (`buffer`, `skin`, `buffer_view`, `sampler`, `light`, `camera`, `accessor`,
  `material`, `mesh`, `animation`, `model`); the `tg3__spec_report` harness,
  the two validators and `tg3__validate_model` remain.

- **2026-11-10** — `tg3__str_eq` and `tg3__str_eq_cstr` refinement proofs
  (`formal/GlTF/C/Proofs/T2Masks.lean`): `str_eq_correct` and the two branches
  `str_eq_cstr_null` / `str_eq_cstr_ptr`, built on `commonPrefix`/`memcmpAt`
  and `strlenFrom` characterisation lemmas (`commonPrefix_props`,
  `memcmpAt_zero_iff`, `memcmpAt_result_lt`, `strlenFrom_eq_of`,
  `ptrUnpack_pack`, `load_ptr_of_block`), plus new `EvE.memcmp` / `EvE.strlen`
  proof rules in `Logic.lean`. `tools/cdiff.py` now also tests string equality
  (`streq`, `streqc`, `streqcnull` cases; 10 891 cases, 0 mismatches).
- **2026-11-09** — T2 predicate helpers proven: `idx_ok_correct`,
  `opt_idx_ok_correct`, `range_fits_correct`, `ct_ok_for_accessor_correct` and
  `ct_ok_for_sparse_index_correct` (plus the `Int32`/`u64` evaluation lemmas they
  need: `evalBin_ge_i32_toInt`, `evalBin_gt_u64`, `evalBin_le_u64`,
  `evalBin_sub_u64`, `evalBin_add_u64'`, `evalUn_neg_i32_one`, `evCastI32ToU32`,
  `evCtChainStep`, `toInt_i32_inj`). `tools/cdiff.py` now also tests these five
  predicates against the real C (`idx`, `optidx`, `fits`, `ct`, `sct` cases;
  10 971 cases, 0 mismatches).
- **2026-11-08** — T2 restructured: the two big validators are now split into
  pure predicates (`tg3__indices_ok`, `tg3__ranges_ok`, plus the helpers
  `tg3__idx_ok`, `tg3__opt_idx_ok`, `tg3__range_fits`, `tg3__ct_ok_for_accessor`,
  `tg3__ct_ok_for_sparse_index`) that translate to MiniC, and reporting wrappers
  that take their verdict from them. `tools/cdiff.py` now also differentially
  tests `tg3_component_size`, `tg3_num_components`, `tg3__b64_decoded_len`,
  `tg3__b64_decode_char`, `tg3_is_data_uri` and `tg3__unit_interval`
  (1133 cases, 0 mismatches). Two real defects were found and fixed by those
  cases: the translator kept the surrounding quotes of every C string literal
  (`Gen.literals` used to spell `"data:"` rather than `data:`), and
  `B64.decodedLen` did not model the `uint64_t` wrap of `n * 3`.
- **2026-11-07** — T1 complete: GLB parse, byte writers, header writers, and
  `tg3__glb_layout` (`glb_layout_correct`). T3 helpers landed:
  `component_size`, `num_components`, `b64_decoded_len`, `b64_decode_char`.
  T2 started: `buffer_mask`, `skin_mask`. See the [status table](#status).
  Lean 4 documentation: <https://lean-lang.org/documentation/>.
- glTF 2.1 (draft) GLB v3 framing (64-bit chunk lengths) is covered by the
  verified `Glb.parseFrame` / `Glb.layout` and the header writers.

## Build and check

```sh
cd formal
lake build                                  # spec, tests, MiniC, all proofs (~3 min)
lake env lean tools/check_axioms.lean       # audit all imported GlTF theorems
python3 tools/c2lean.py --check             # GlTF/C/Gen.lean matches tiny_gltf_v3.c
python3 tools/cdiff.py --n 1000             # differential suite
python3 tools/cdiff.py --buffers-only --n 1000  # focused writer buffer checks
cc -std=c11 -O2 tools/dtoa_check.c -o /tmp/dtoa_check && /tmp/dtoa_check
cc -std=c11 -O2 -DTINYGLTF_JSON_NO_STDLIB tools/dtoa_check.c -o /tmp/dtoa_ns && /tmp/dtoa_ns
```

`tools/c2lean.py` needs `clang` (it reads `clang -Xclang -ast-dump=json`);
`tools/cdiff.py` additionally needs a C compiler with ASan/UBSan.

## Status

| Tier | C code | What is proven | Status |
|---|---|---|---|
| Spec | — | `Validate.validate` (all strictness levels), `Glb.parseFrame`, `Glb.layout` | done |
| Spec proofs | — | `validate_ok_iff_safe`, `validate_strict_ok_iff`, `accessor_element_in_buffer`, `attribute_resolves`, `scene_node_resolves`, `parseFrame_ok_in` (every reported chunk is inside the input) | done |
| T1 (parse) | `tg3__rd_u32le`, `tg3__rd_u64le`, `tg3__glb_frame_parse` | `glb_frame_parse_refines`: for **every** input, no UB, terminates, returns the code of `Glb.parseFrame`, writes only `*f`, and `*f` holds the specified frame | **done** |
| T1 (write) | `tg3__wr_u32le`, `tg3__wr_u64le` | **`wr_u32le_writes`** / **`wr_u64le_writes`**: for every offset and value the C writers store exactly `encodeLE 4 v` / `encodeLE 8 v` at `p + off`, touching nothing else (no UB, terminate). Supporting: `splice_append`, `splice_getElem?`, `read_prefix/suffix`, `store_int`, `stores4`, `encodeLE_add/mod/8_eq` | **done** |
| T1 (header) | `tg3__glb_align4`, `tg3__glb_write_magic`, `tg3__glb_write_header32`, `tg3__glb_write_header64`, `tg3__glb_write_headers` | **`align4_correct`** (`align4` = `Glb.align4`), **`write_magic_writes`** (`"glTF"` at offset 0), **`write_header32_no_bin`/`write_header32_bin`/`write_header64_no_bin`/`write_header64_bin`** (exact field splices for both `has_bin` branches), and **`write_headers32_writes`/`write_headers64_writes`** (magic + dispatcher) | **done** |
| T1 (layout) | `tg3__glb_layout` | **`glb_layout_correct`**: for every input, no UB, terminates, returns 1 iff `Glb.layout` is `some`, and on success leaves exactly the specified `tg3__glb_frame` (as `frameBytes`) and total size in `*total_out` | **done** |
| T2 | `tg3__spec_*_mask`, `tg3__indices_ok`, `tg3__ranges_ok`, `tg3__spec_ok`, `tg3__validate_code`, the reporting passes `tg3__validate_indices` / `tg3__validate_resources` / `tg3__validate_spec`, and `tg3__validate_model` | verdicts equal `Validate.*`; reporting passes are UB-free, terminate and do not change the verdict | **done**: all eleven `*_mask_correct`, **`ranges_ok_correct`**, **`indices_ok_correct`**, **`spec_ok_correct`**, **`validate_code_correct_layout`**, the reporting passes (**`validate_indices_call`**, **`validate_resources_call`**, **`validate_spec_call`**, with **`spec_report_call`** = `Report.specReport`), and **`validate_model_call`**: the real wrapper returns `Validate.validate o mo`. Only the sink's message text is unverified. `ModelLayout` locates arrays by block and offset and allows null pointers for empty arrays (`modelLayout_empty`) | **done** |
| T3 | base64, data-URI, `tg3_component_size`, `tg3_num_components`, `tg3_accessor_byte_stride`, the arena (`tg3__arena_init/new_block/alloc/strdup/destroy`) | `GlTF/B64.lean`, `GlTF/Arena.lean`, `GlTF/DataUri.lean`; **`component_size_correct`**, **`num_components_correct`**, **`b64_decoded_len_correct`**, **`b64_decode_char_correct`**, **`accessor_byte_stride_correct`**, **`b64_decode_into_correct`**, **`b64_trim_len_correct`**, **`is_data_uri_ptr/null_correct`**, **`parse_data_uri_ptr/null_correct`**, **`decode_trimPad`** / **`decode_fits`**; arena: **`arena_init_call`**, **`new_block_call`**, **`arena_alloc_call`**, **`strdup_body`**, **`destroy_body`** with the invariant `ArenaAt` and `ArenaKeep` for T5; glue over the arena: **`b64_decode_arena`**, **`decode_data_uri_arena`**. `tg3__arena_create` is verified in T6 (`arena_create_raw`) | **done** |
| T4 | JSON lexer + number parsing (`tinygltf_json_c.h`) | memory safety, termination, grammar conformance; **correctly rounded** `strtod` (decision recorded) | **done**: `GlTF/Json.lean` spec (grammar, string decoding, exact decimal value, `IsRNE`, normal/subnormal grid nearest mantissa, rounding-error bound, overflow threshold `RoundsTo`), `tg3json__hex4`, `tg3json__skip_ws`, `tg3json__parse_int64_span`, and `tg3json__parse_string_raw` verified; JSON number conversion `tg3json__parse_f64_c` is verified (`parse_f64_c_correct`): exact nearest-even finite binary64 for valid span under the parser gate, overflow rejected, malformed/trailing input rejected, `*out`/non-scratch unchanged on 0, via scanned 800-digit sticky state and translated bignum/scan/round helpers (`f64_scan_correct`, `f64_round_correct`, `postExpResult_eq_roundLexemeBits`). The tree parser is verified for soundness (`value_claim_all`, `array_claim_all`, `object_claim_all`): no UB, termination, exact value on success, nothing leaked on failure; includes `parse_float32`. `tg3json__parse_impl` and the public wrappers are verified in the same sense (`parse_impl_call`, `parse_n_opts_correct`, `parse_n_correct`, `parse_correct`). Valid input is accepted unless the depth limit or a resource limit is reached (`DocPost.accept`) |
| T5 | JSON tree → `tg3_model` (arena) | memory safety under an allocator spec; result corresponds to a Lean `fromJson` | with file and stream callbacks (see below), without `store_original_json`: `GlTF/FromJson.lean`; **`World.from_json_ok`**, **`World.modelLayout`**, **`World.DocR.ok`** | **done** |
| T6 | `tg3_parse`, `tg3_parse_glb`, `tg3_parse_auto`, `tg3_parse_file` (their `tg3__parse_*_core`) | composition of T1–T5: parsing untrusted bytes never hits UB; `TG3_OK` ⇒ the output holds the `fromJson` model of the input, buffer contents included, `WellFormedSafe` (and `WellFormedStrict` under `TG3_STRICT`): **`json_core_ok`**, **`glb_core_ok`**, **`auto_core_ok`**, **`file_core_ok`**, **`Parsed.safe`**, **`Parsed.strict`** | **done**, same configuration as T5 |
| -- | error stack: `tg3__error_store_msg`, `tg3__error_reserve`, `tg3__error_record`, `tg3__error_record_text`, `tg3_error_stack_init/free`, `tg3_errors_*` | memory safety, termination, stored contents, no leaks, frame | **done** (`ErrStack`), linked to the parser proofs (`ErrLink`, `ErrParse`); `tg3__format_error` is outside |
| T7 | base64 encoder (`tg3__b64_char`, `tg3__b64_encode`); JSON tree helpers (`tg3json__init_value` callers); serializer (`tg3_write_to_memory`) | `parse (write m) ≈ m` for the **specification** `write`: **`write_read`**, **`write_fromJson`**, **`parsed_written`** | **done** at the level of the specification; the base64 encoder C helpers are verified in `T7B64` (**`b64_char_correct`**, **`b64_encode_body_success`**, **`b64_encode_body_fail`**); the value constructors and the reserve helper (`ReservePost`) are verified in `T7Tree`; `T7Buffer` and `T7Append` prove byte-buffer growth, append and putc; `T7Array` proves array append by ownership transfer; `T7Object` proves object set by ownership transfer (`object_set_take_n_correct`, `object_set_take_correct`); `T7String` proves the NUL-terminated string wrapper (`value_init_string_correct`); `T7Indent` proves the indentation writer (`indent_correct`); `T7Itoa` and `T7Utoa` prove signed and unsigned integer formatting (`itoa_correct`, `itoa_call_dst`, `utoa_correct`, `utoa_call_dst`); `T7WriteExp` proves the exponent writer (`write_exp_correct`, `write_exp_call_dst`); `T7Fdd` proves the decimal digit layout writer (`format_decimal_digits_correct`, `format_decimal_digits_call_dst`); `T7Escape` proves the hex digit and string escape helpers (`hex_lower_correct`, `hex_lower_call_dst`, `json_escape_byte_correct`, `json_escape_byte_call_dst`); `T7FpClass` proves the IEEE-754 NaN/Inf bit classifiers and the real-token non-finite check (`is_nan_bits_correct`, `is_inf_bits_correct`, `real_token_is_nonfinite_correct` and `_call_dst` corollaries); `T7Quote` proves the quoted string writer (`stringify_quoted_correct`, `stringify_quoted_call_dst`); `T7DtoaSpecial` proves the `dtoa_c` special-value token writer (`dtoa_special_bits_correct`, `dtoa_special_bits_call_dst`); `T7Sep` proves the array/object separator and indentation writer (`write_sep_indent_correct`, `write_sep_indent_call_dst`); `T7Close` proves the array/object closing writer (`close_container_correct`, `close_container_call_dst`); `T7RealToken` proves the `TG3JSON_REAL` token writer (`write_real_token_correct`, `write_real_token_call_dst`); `T7IntToken` proves the `TG3JSON_INT` token writer (`write_int_token_correct`, `write_int_token_call_dst`); `T7LitToken` proves the `null`/`bool` literal writer (`write_lit_token_correct`, `write_lit_token_call_dst`); `T7Colon` proves the object colon separator writer (`write_colon_sep_correct`, `write_colon_sep_call_dst`); `T7StringToken` proves the string/key token wrapper (`write_string_token_correct`, `write_string_token_call_dst`); `T7OpenBracket` proves the container opening bracket writer (`write_open_bracket_correct`, `write_open_bracket_call_dst`); `T7RealTokenAt` proves the NUL-terminating real token writer (`write_real_token_at_correct`, `write_real_token_at_call_dst`); `T7KeyColon` proves the member key + colon writer (`write_key_colon_correct`, `write_key_colon_call_dst`); `T7JsonTake` proves the model serializer's `set_take`/`push_take` wrappers (`json_set_take_correct`, `json_push_take_correct` and call forms); `T7NonFinite` proves the serializer's non-finite real tree check (`json_tree_has_nonfinite_correct`, `json_tree_has_nonfinite_call_dst`); `T7SerValue` proves the recursive serializer body `tg3json__stringify_value_ex` (296) by structural induction on `ValAt` (`stringify_value_ex_call`); `T7SerResult` proves `tg3json__stringify_result` (299) (`stringify_result_call`); `T7SerTop` proves `tg3json_stringify` (297) and `tg3json_stringify_pretty` (298) and top-level `callFunc` correctness theorems returning `Write.dump` bytes and `*out_len` (`stringify_callFunc_ok`, `stringify_pretty_callFunc_ok`). Model writer helper proofs cover 300–328 under the conditions below. Writer option initialization (329) is proved in `T7Options` and asset serialization (330) in `T7Asset`. Buffer, buffer view and accessor serialization (331–339) are proved in `T7ModelBuffer`, `T7BufferView`, `T7Accessor` and their helper modules. Object writers through 366 and helpers 369–370 have the coverage detailed below. The model and public writer proofs in `T7Root` and `T7WriteRefines` cover the input domain below. |

## Layout

| File | Contents |
|---|---|
| `GlTF/Basic.lean` | `F64` (IEEE-754 doubles as bit patterns, with C comparison semantics), byte strings, index helpers |
| `GlTF/Model.lean` | the glTF object model, field-for-field with the `tg3_*` structs |
| `GlTF/Validate.lean` | normative validation rules: `indicesOk`, `rangesOk` (memory safety) and `*Mask` (spec conformance), `validate`, `WellFormedSafe`, `WellFormedStrict` |
| `GlTF/Glb.lean` | GLB v2 / v3 (glTF 2.1, spec-unstable) framing: `parseFrame`, `layout`, `parseFrame_ok_in` |
| `GlTF/Safety.lean` | theorems about the validation spec |
| `GlTF/Tests.lean` | kernel-checked regression tests, incl. MiniC negative controls (out-of-bounds access is UB) |
| `GlTF/C/Semantics.lean` | MiniC: syntax, values, byte-addressed memory, executable big-step semantics with explicit UB |
| `GlTF/C/Gen.lean` | **generated** from `tiny_gltf_v3.c` by `tools/c2lean.py` — do not edit |
| `GlTF/C/Logic.lean`, `Hoare.lean` | proof rules (`EvE`, `ExS`, total-correctness triples), all derived from the semantics |
| `GlTF/C/Lemmas.lean` | arithmetic / byte-encoding lemmas for symbolic execution |
| `GlTF/C/Splice.lean` | byte-range rewrite algebra used by the writer (`splice*`, `read_*`, `store_int`) |
| `GlTF/B64.lean` | base64 decoder specification (`charValue`, `step`, `decode`, `decodedLen`) |
| `GlTF/Report.lean` | push-counter specification of the spec-rule reporter (`specReport`) |
| `GlTF/Arena.lean` | arena specification (`Arena.init`, `newBlock`, `alloc`, `allocMany`) |
| `GlTF/DataUri.lean` | `tg3__decode_data_uri` specification over the arena (`DataUri.decode`, `mimeOut`) |
| `GlTF/Write.lean` | writer specification, reader of all members |
| `GlTF/WriteText.lean`, `WriteObj.lean`, `WriteRead.lean`, `WriteRead2.lean`, `WriteBytes.lean`, `WriteDoc.lean`, `WriteCore.lean` | round trip: text, members, each kind of object, base64 and GLB, whole file, link to `fromJson` and T6 |
| `GlTF/C/Mono.lean` | more fuel never changes a result |
| `GlTF/C/Push.lean` | `execP`: MiniC with the C error functions run at every `.sink` |
| `GlTF/C/Frame.lean` | syntactic frame rule `ExS.frame` (unassigned locals are preserved) |
| `GlTF/C/Proofs/*.lean` | T1 proofs (`GlbParse`, `Loop`, `GlbMain`, …), T2 (`T2*`: masks, ranges, indices, `T2IndicesOk`, `T2Verdict`, reporting passes `T2SpecReport` / `T2IndicesReport` / `T2ResourcesReport`, wrapper `T2ValidateModel`), T3 (`T3`, `T3Data`, `T3Trim`, arena `T3Arena` / `T3ArenaOps`, glue `T3Glue` / `T3DataUriGlue`), T4 (`T4*`), T5 (`T5*`), T6 (`T6Raw` set-up steps, `T6Small`, `T6Text`, `T6Parse`, `T6File`, `T6Files`), T7 base64 (`T7B64`), JSON tree construction (`T7Tree`, `T7Array`, `T7Object`, `T7String`), writer buffers, integer, exponent and decimal digit layout formatting, string escaping, float non-finite checks, quoted string writing, dtoa special values and array/object separators, closers and real tokens (`T7Buffer`, `T7Append`, `T7Indent`, `T7Itoa`, `T7Utoa`, `T7WriteExp`, `T7Fdd`, `T7Escape`, `T7FpClass`, `T7Quote`, `T7DtoaSpecial`, `T7Sep`, `T7Close`, `T7RealToken`, `T7IntToken`, `T7LitToken`, `T7Colon`, `T7StringToken`, `T7OpenBracket`, `T7RealTokenAt`, `T7KeyColon`, `T7JsonTake`, `T7NonFinite`, JSON serializer (`T7SerBase`, `T7SerLeaf`, `T7SerValue`, `T7SerResult`, `T7SerTop`)), model writer helpers (`T7Stack`, `T7Scalar`, `T7SetString`, `T7Ensure`, `T7Extension`, `T7SerializeString`, `T7Defaults`, `T7Numbers`, `T7Strings`, `T7ExtFields`, `T7Owned`, `T7ValueLoop`, `T7Convert`, `T7Members`, `T7Nested`, `T7Extras`, `T7Texture`, `T7TextureSpec`, `T7Options`, `T7Asset`), callbacks (`ExtStep`, `ExtUri`, `T5Held`, `T5File`, `T5Stream`), error stack (`ErrPool`, `ErrOps`, `ErrStack`), link to the parser (`ErrAt`, `ErrLink`, `ErrParse`) |
| `CDiff.lean`, `tools/cdiff*.{py,c}` | three-way differential testing driver |

## What is trusted

A proof here is a statement about the MiniC semantics of the C source, so
the trusted base is:

* **the Lean kernel**;
* **the MiniC semantics** (`GlTF/C/Semantics.lean`, ~500 lines). Every
  operation that is undefined in C11 and can occur in the subset is `ub`:
  signed overflow, division by zero, oversized shifts, out-of-object loads,
  stores and pointer arithmetic, reading an uninitialised local. Pointer
  difference is defined only within one object and is emitted only for
  byte-sized pointees (MiniC offsets are bytes). Memory is
  little-endian and byte addressed. Not modelled: strict aliasing, alignment,
  `volatile`, concurrency;
* **the translator** `tools/c2lean.py` and **clang's front end** (types and
  implicit conversions come from clang's AST; record layouts are measured by
  compiling a probe with the same compiler). The translator rejects anything
  outside the subset instead of guessing;
* **the target**: proofs assume an LP64, little-endian ABI (x86-64,
  AArch64, RISC-V 64 in practice) — the layout the probe measured;
* **the C compiler**: there is no link to compiled machine code;
* **error reporting**: `tg3__error_push` / `tg3__error_pushf` are `Stmt.sink`
  in the parser proofs, and `ErrLink` proves that running the verified functions
  behind them (`ErrPool`, `ErrOps`, `ErrStack`) at every push never fails and
  changes nothing for the parser. Trusted are: `tg3__format_error` (that it stays inside
  its 1024-byte buffer; its output is arbitrary in the proofs), the two wrappers
  that call it or pass their arguments on (`push` in `Push.lean` states what
  they do), and the split into two memories: the parser and the error stack
  each have their own allocator state, so that they draw on one heap, and could
  exhaust it for each other, is not modelled. `tg3__sys_alloc` /
  `tg3__sys_free` (`TINYGLTF3_MALLOC` / `TINYGLTF3_FREE`, as `Stmt.alloc` /
  `Stmt.freeAny`) are trusted;
* **the user allocator**: the arena's callbacks `alloc.alloc` / `alloc.free`
  are modelled by `Stmt.alloc` (fresh ids from the allocator metadata
  block, failure once its byte budget is spent) and `Stmt.free` (the block
  must be live and freed with its exact size). Real address alignment is the
  allocator's job: proofs give 8-byte alignment of offsets inside a block,
  whose payload starts at offset 32; `user_data` is not evaluated.
  `tg3__select_allocator` (choosing the default or user allocator) is not
  translated;
* **the callbacks** (`Stmt.ext`, `extStep`): that `read_file`, `free_file` and
  the stream callbacks keep their side of the contract. They do not touch
  the parser's memory or the model, and `read_file` returns a block of its own
  that stays unchanged until `free_file`. Files are smaller than 4 GiB. Not
  modelled: `user_data` and the element index. The
  theorems do not say:
  - that a stream callback can follow the pointers inside an element (only the
    element itself is proved readable);
  - that a borrowed buffer stays readable. The address of its data is
    specified (the BIN chunk in the input); keeping the input alive is up to the
    caller, as `borrow_input_buffers` documents;
  - which call answered, if `read_file` gives different files for one path at
    different times: only that some call would give this data for this path. For
    a `read_file` that reads from a fixed file system there is no such gap
    (`T6Files`);
  - that a path is the one the author of the asset meant. It is built from the
    percent-decoded URI (`uriPath`); other parts of URI syntax, such as `?` and
    `#`, have no special meaning. The `uri` callbacks of the options are unused.
  The stdio functions behind `TINYGLTF3_ENABLE_FS` are outside the proof;
* **the public wrappers**: `tg3_parse`, `tg3_parse_glb`, `tg3_parse_auto` and
  `tg3_parse_file` declare the scratch objects on the stack, select the
  allocator (`tg3_parse_file` also copies the options, which its core writes
  to, and fills in the stdio callbacks) and call the verified
  `tg3__parse_*_core`;
* **the JSON lexer's allocator wrappers**: `tg3json__mem_alloc(size)` /
  `tg3json__mem_free(ptr, size)` in `tinygltf_json_c.h` are translated as
  the same `Stmt.alloc` / `Stmt.free` primitives. Their bodies
  (`TINYGLTF_JSON_MALLOC` / `TINYGLTF_JSON_FREE`) are outside the proof.

**The writer (T7)** has a specification and a conditional proof of the C memory writer. In addition to
the JSON tree helpers listed above, the base64 helpers
`tg3__b64_char` and `tg3__b64_encode` are translated and proved in `T7B64`.
The model writer proofs require space in the stack window, valid input
representations, disjoint storage for protected keys and suitable length
bounds. Body postconditions can describe memory before `callS` removes
the temporary. `Extension.call_frame` preserves the caller stack prefix,
protected inputs and bounds on the returned child's storage. The proofs
of 315 and 322 in `T7Overlay` also establish ownership of the parent
after updating a nested object.

For 324–328, source predicates specify the MiniC reads of fields and
guards in memory that preserves the input. Conversion requires sufficient
stack slots for the maximum active depth. Each object or extension stream
may contain one empty key, including the null-pointer fallback. Repeated
empty names are outside the lookup proof. The extras proof requires the
parent to lack an `extensions` member when adding a nonempty map.
The failure proofs track cleanup and which values can be freed. The
differential tests additionally check allocation balance for the fixtures.

The options theorem uses the layout and constants from the default
translator build. `GlTF/C/WriteOptions.lean` puts the five flags of
`Write.Options` in the C structure with image embedding off and default
memory settings. The initializer theorem instantiates it with the default
flags.

For asset serialization, `Asset.Source` describes a readable 136-byte
LP64 asset with four string fields and an extras structure. The output
is a separate caller-owned stack cell. `Asset.Keys.ofLiterals` checks
the seven key offsets in the generated literal block. The translator
represents the by-value `tg3_str` member passed to `tg3__serialize_str`
by its address. This rule relies on the helper reading the fields before
any writes and leaving the input unchanged. It applies only to member
arguments of this helper.

For buffers, buffer views and accessors, the respective `Source`
predicates in `Convert.Record.ModelBuffer`, `View` and `Accessor`
require readable LP64 fields that agree with the specification under
writes to disjoint storage. The caller supplies the generated literals,
a live output cell and a stack prefix. The depth plus extras recursion
fuel must leave three slots for buffers and views or five for accessors.
An explicit nonempty URI takes priority. When embedding a nonempty
payload, the count must match the modeled bytes, which must be readable
and shorter than 2^62 bytes. Borrowed data has no modeled payload in
`Write.bufBytes`. Nonempty accessor bounds require readable doubles
with a 32-bit count. Sparse child fields are required only when enabled.
These proofs return the specified JSON tree on success and a null output
on failure.

The later record proofs use the same LP64 read and stack assumptions.
The `Source` predicates specify the data needed at each field. Fixed
vectors must have the correct length. Attribute keys must be nonempty.
String comparisons require the source offset to fit the pointer model.
Array element proofs read the original model through a frame that
preserves live input blocks. These are conditions on the supplied
model representation. An end-to-end proof that the parser establishes
all of them remains open.

| IDs | Proof modules | Coverage |
| --- | --- | --- |
| 340–344 | `T7Resources` | Image, sampler, texture, audio source and file |
| 345–346 | `T7Pbr`, `T7Material`, `T7TextureField` | PBR, material and typed LODs |
| 347–351 | `T7Attributes`, `T7Targets`, `T7Primitive`, `T7RecordLoop`, `T7Series`, `T7Mesh` | Attribute maps, morph targets, primitives, arrays and mesh |
| 352 | `T7Node` | Matrix and TRS precedence, weights, children, light, emitter and LOD updates |
| 353, 370 | `T7Skin` | Required joints, including null input |
| 354–358, 369 | `T7Animation`, `T7Projection`, `T7Series` | Target, channel, sampler and animation |
| 359–361 | `T7Projection`, `T7Camera`, `T7Required` | Perspective, orthographic and camera type selection |
| 362 | `T7Overlay` | Scene nodes and audio emitter lists |
| 363–366 | `T7Projection`, `T7Light`, `T7Emitter`, `T7OptionalChild` | Spot, light, positional properties and audio emitter |
| 367 | `T7Model`, `T7Sections`, `T7ChildSection`, `T7AddSection`, `T7Root` | Metadata, 14 direct arrays, raw extras/extensions, lights, audio sources and emitters |
| 368 | `T7Public`, `T7WriteEntry`, `T7Render`, `T7WriteJson`, `T7WriteGlb`, `T7WriteRefines` | Argument rejection, defaults, tree creation, nonfinite rejection, JSON, GLB, overflow, allocation failures and publication |

The typed extension proofs in `T7Subtree`, `T7Focus`, `T7EnsurePart`,
`T7Replace` and `T7Edit` isolate a child and reassemble the parent with
its other members intact. `T7Typed`, `T7Decoration` and `T7Overlay`
connect this operation to the specification, including key order.
A negative index or an empty list leaves the raw members alone. For
nonempty root arrays, `T7AddSection` preserves an existing raw member
even if its value has a different JSON type. The root and record proofs
require readable array data and `OverlayRoom` bounds on the byte size of
the extension map and the selected child after one more entry. Root
extras must remain readable while the array temporaries are reserved.

### Public memory writer

`PublicWrite.refines` in `T7WriteRefines` relates the actual MiniC
`callFunc` for 368 to `Write.write`. For all sufficiently large fuel values
the call terminates without MiniC undefined behavior. On success the pointer
and length describe exactly the specified bytes. Error 50 leaves both slots
zero. Errors 80 and 81 also leave both slots zero and imply that the
specification returns no document. The theorem allows allocation failure
and does not prove a sufficient memory budget or a global leak bound.
`PublicWrite.invalid_args` covers the separate null argument path.

The hypotheses use two distinct eight-byte output blocks, a valid error
sink, sufficient stack space and the source predicates above on memory
after output reset and option selection. `Printable` requires a tree rank
below 32768, signed 64-bit integers, finite real bit fields, the serializer
length bound, and `fmt = Dtoa.canonicalFmt`. `IntFit` checks integer bounds
and checks that each real has an exponent below 2048 and a 52-bit mantissa;
`valFits` records the corresponding tree property, and
`finite_eq_valNonfinite` relates `Write.finite` to the C non-finite check.
The serializer calls 372 directly and uses the proven `Dtoa.bitsToken` /
`Dtoa.canonicalFmt` formatter, so no token table or `RealOracle` is
needed. GLB also needs a readable first buffer when present and a valid
width flag. The proof covers compact and pretty JSON, both GLB widths,
empty and nonempty BIN data, and padding. `Matches` records the three
outcome classes: code 80 with the specification returning no document,
codes 50/81 with both output slots zero (and no document for 81), and
code 0 with a delivered block equal to `Write.write`.

For a successful result from `PublicWrite.refines`, `Matches.read` in
`T7RoundTrip` proves the delivered block reads back as the normalized
model under the round-trip conditions below. `Matches.readCanonical` and
`Matches.parsedCanonical` specialize this to `Dtoa.canonicalFmt` using
`Dtoa.canonicalFmt_ok`, without a formatter or table hypothesis.
`Matches.parsed` further specializes the canonical form to self-contained
documents. Given a successful T6 parse with
binary64 numbers and borrowing off, the parsed C model represents the
normalized core model and passes validation. This implication does
not establish that every such parse succeeds.

### Decimal formatter

The entry point is `GlTF.C.Proofs.Dtoa.call_correct` in `T7DtoaTotal`.
For every bit pattern below 2^64, a destination with at least 64 bytes
remaining at its offset, and a `StackPrefix` with five free slots,
the MiniC call terminates for all sufficiently large fuel budgets.
The theorem supplies the token, extra bytes, final memory and a fuel
threshold. The return pointer delimits the token. The entire write,
including any extra bytes, is at most 49 bytes. After `restoreStack`,
only that byte range differs from caller memory.

- `Token.finite` supplies `Write.FmtOk` and proves the serializer leaves
  the token unchanged. `Token.special` identifies the NaN and signed
  infinity tokens and their serialization as JSON `null`.
- `Dtoa.run_total` specializes the theorem to isolated execution.
  `Dtoa.run_correct` covers every successful fuel budget.
  `Dtoa.validate_iff` proves that matching the returned bytes suffices
  for validation with `renderToken`.
- `Dtoa.canonicalFmt` is a deterministic formatter defined from
  `run_total` (no token table). `Dtoa.canonicalFmt_ok` proves
  `Write.FmtOk` for every finite `Binary64`. The serializer invokes 372
  directly through `.callS ... 372` and `T7SerValue`/`T7SerTop` thread
  the stack prefix for that call; no external token-table step remains in
  the translated serializer.
- `T7DtoaDecode`, `T7DtoaDispatch`, `T7DtoaArithmetic` and `T7DtoaStore`
  prove bit decoding, stack allocation, special handling, signed
  arithmetic and initial limb writes. `T7DtoaWork`, `T7DtoaPowers`,
  `T7DtoaAdjust`, `T7DtoaEstimate` and `T7DtoaInit` establish the
  normalized state required by `core_exec`. `T7DtoaCorrect` composes
  the finite paths. `T7DtoaValid` proves token byte properties.


`T7DtoaDigits`, `T7DtoaNormalize`, `T7DtoaInterval`, `T7DtoaEmit`,
`T7DtoaParse` and `T7DtoaDecimal` model the calculation using unbounded
integers. `DtoaDigits.binary64_decimal` starts with a finite nonzero
binary64 value. It covers normalization, both rounding margins, the
17-digit bound, ties to even, carries across trailing nines, and
recovery of the signed value by the specification parser. The
`Normal.capacity` bound covers 17 positions in the digit loop.
The C loop accumulates up to 17 digits in a single unsigned integer,
rounds by adding one when needed, then removes trailing zeros before
calling `tg3json__utoa`. In `T7DtoaNormalize`, `scalar_bound` proves the
rounded coefficient fits in 64 bits, `scalar_trim` proves each division
preserves the value and decreases the positive coefficient, and
`scalar_carry` connects the increment to the reference digit list.
`T7DtoaReference` supplies a decimal spelling with an explicit exponent
and handles signed zero. `DtoaDigits.reference_ok` proves the total
finite-value contract. The C writer can use a different spelling.

`T7DtoaScale` proves the two loops of C helper 371 given a nonnegative
signed count and a result below 2^5856. The layout proof in `T7Fdd`
requires room for the digits plus 32 bytes, which fits the writer's
64-byte buffer for at most 17 digits.

`T7DtoaRun` runs the translated C function 372 with a 64-byte buffer.
`T7DtoaToken` proves that checking the entire token once suffices for
all JSON delimiters used by the writer. The old checked-table oracle
module (`T7DtoaTable`, `RealOracle`/`RealOracleCovered`) was removed;
the serializer proof uses the direct 372 call and `Dtoa.canonicalFmt`,
and `Matches.readCanonical` / `Matches.parsedCanonical` in `T7RoundTrip`
need no table hypothesis.

`DtoaDigits.core_exec` in `T7DtoaCore` proves the translated suffix of
372 starting with normalized scratch blocks. For every finite nonzero
binary64 input it executes the digit and trim loops, calls both layout
helpers, and returns a pointer delimiting bytes satisfying `Write.FmtOk`.
It bounds the write by 49 bytes, including any terminating NUL, and
preserves every block outside the output and modified scratch blocks.

- `T7DtoaExtract` proves digit extraction and the upper gap, including
  subtraction of a zero remainder. `T7DtoaMargins` proves the stopping
  and rounding decisions. `T7DtoaLoop` composes the generated statements
  by induction on the remaining digit budget.
- `T7DtoaScalar` connects unsigned arithmetic to the list model.
  `T7DtoaTrim` proves that division removes exactly the carry zeros.
- `T7DtoaLayout` and `T7DtoaSuffix` cover the calls with 20 bytes of
  digit scratch. `T7DtoaSpelling` and `T7DtoaBytes` prove parsing of all
  four layouts, including unsigned positive scientific exponents.

The universal theorem for 372 needs no token table, and the serializer
translation now calls 372 directly rather than using the external token
operation. The proof establishes round-trip correctness. It does not
assert global shortestness among all equivalent decimal strings.

The focused check runs with
`python3 formal/tools/cdiff.py --dtoa-only --n 200000`. It compares C,
the executable Lean reference and Python on finite values and tests
special tokens separately. Direct MiniC probes check the translated
formatter, including subnormals, signed zero, and overflow boundaries.
Table tests reject shadowed bad tokens, truncation and invalid lengths.

Diagnostic formatting in `tg3__format_error`
is also external. The streaming API and stdio part of `tg3_write_to_file`
are outside this proof.

The round trip has conditions (`Ok`), because the format cannot say everything
that the structs can. The main ones: `-0.0` is lost where the default is 0; a
node with a matrix has no other transform; only the projection or spot that
`type` names is written; indices are at least -1, and sizes are below 2^63;
a buffer with a URI has the data that the URI gives; a GLB file needs data for
buffer 0 if that has no URI; if the raw extensions have lights or audio already,
those are written, so they have to agree with the structs. Integers in
the JSON tree have to fit `int64_t` (`fits`), as in every tree of the C code.

The translator and semantics are validated by `tools/cdiff.py`, which runs
the compiled C (with ASan/UBSan), the MiniC interpreter on the translated
code, and the Lean specification on the same random and adversarial inputs and
requires all three to agree.  The inputs cover GLB framing and layout plus the
T2/T3 helpers (`comp`, `ncomp`, `b64len`, `b64char`, `dur`, `unit`) and the
reporting helpers (`specrep`, `reprange`, `idxrep`, which also check real
error-stack pushes against the sink count) and the arena (`arena`, `astr`:
allocation results, copied bytes, and free sizes checked by a counting
allocator), plus the JSON lexer (`i64span`, and `jstr` for
`tg3json__parse_string_raw`: decoded bytes, end position and leaks; on a
reject the error position is compared between C and MiniC only, since the
spec has none), the model builder (`mdl`, `mdlspec`), the public parse
functions (`entry`, `entryspec`; `entryerr` for the errors they report, C
against `execP` only), the writer buffer (`wbuf`: append, putc and append under one allocation budget,
including failed growth and retries), nested integer-array construction
(`stackarr`, also available via `python3 tools/cdiff.py --stack-only`,
checks caller storage, callee cleanup and heap usage at allocation
boundaries), model writer helpers (`member`, also available via
`python3 tools/cdiff.py --members-only`, compares status and successful
trees and checks cleanup after freeing the result), writer option defaults
(`wopts`, included in `--members-only`), the writer (`wr` and `wrspec`),
the same with scripted file and stream callbacks
(`cbf`, `cbferr`) and the error stack (`errs`).

The writer tests compare the first file and the outcome of writing it
again after parsing. Focused `wr` inputs run C, MiniC, and the specification.
The MiniC run checks output length and surviving writer allocations.
The MiniC writer runs the direct 372 DTOA call without any token table in
memory. The Lean specification side still derives the reference decimal
tokens from the C output for its `wrspec` comparison, and the separate
formatter probes run 372 directly. Large mutated documents use `wrspec` to compare C with
the specification directly. Use `--writer-minic-all` to include these in
the interpreter run as well. Full documents can take minutes each.

## Spec ↔ C mapping

| Lean | C |
|---|---|
| `Validate.indicesOk` | `tg3__indices_ok` (reported by `tg3__validate_indices`) |
| `Validate.rangesOk` | `tg3__ranges_ok` (reported by `tg3__validate_resources`) |
| `Validate.specOk` | `tg3__spec_ok` (reported by `tg3__validate_spec`) |
| `Validate.bufferMask`, …, `Validate.modelMask` | `tg3__spec_buffer_mask`, …, `tg3__spec_model_mask` (same bit numbers as the `TG3__R_*` macros) |
| `Validate.validate` | `tg3__validate_code` (returned by `tg3__validate_model` / `tg3_validate`) |
| `GlTF.B64.trimLenFrom` | `tg3__b64_trim_len` |
| `GlTF.B64.isDataUri` | `tg3_is_data_uri` |
| `GlTF.B64.parseDataUri` | `tg3__parse_data_uri` |
| `Validate.bufferOk`, `Validate.bufferViewOk` | `tg3__buffer_ok`, `tg3__buffer_view_ok` |
| sparse range helpers | `tg3__sparse_count_ok`, `tg3__sparse_indices_ok`, `tg3__sparse_values_ok`, `tg3__accessor_span_ok` |
| `Glb.parseFrame` | `tg3__glb_frame_parse` |
| `Glb.layout` | `tg3__glb_layout` |
| `Write.b64Char`, `Write.b64Encode` | `tg3__b64_char`, `tg3__b64_encode` |
| `Write.write`, `Write.toJson` (under the writer hypotheses above) | `tg3_write_to_memory`, `tg3__serialize_model` |

When changing any of these C functions, update the Lean side, run
`tools/c2lean.py` and re-run `lake build`; the proofs will point at what
changed.

## Design notes

* Doubles are bit patterns (`F64`) with comparison defined on the bits
  (`F64.key`), so rules such as `0 <= alphaCutoff` are decidable and NaN
  fails every range check, exactly as in C.
* Loops in translated functions are hoisted into named `Stmt` definitions
  (`…_loopN`) so proofs can reason about them separately.
* String comparisons go through the internal pointer-based helpers
  `tg3__str_eq` / `tg3__str_eq_cstr` (the public by-value functions are thin
  wrappers). This keeps struct-by-value ABI modelling out of MiniC.
* Pointers stored in memory are modelled as the packed pair
  `(block, offset)` in 8 bytes (`ptrPack`/`ptrUnpack`); the verified core never
  round-trips a pointer through integer representation.
* `memcmp`/`strlen` are modelled by `Expr.memcmp`/`Expr.strlen` with their
  C-standard semantics (`memcmp` compares as `unsigned char`, `strlen` counts
  to the first NUL and is UB if there is none).
* Expression-level calls run in a read-only mode (stores are UB); the
  translator only emits them for functions that do not write memory, and the
  semantics enforces it.
