# Resume Notes — TinyGLTF v3 T7 C-writer verification

## 2026-12-31 Phase 1 direct DTOA integration checkpoint

Direct DTOA integration is complete in the translator and proofs.
`c2lean.py` no longer emits `.ext .dtoa` for `tg3json__dtoa_c`; the
serializer emits `.callS ... 372`, and the serializer stack requirement is
now seven slots. `T7SerValue` proves the real branch from
`Dtoa.call_correct` and `Dtoa.bitsToken`; `SerCtx` threads the caller
`StackPrefix`; `Printable` uses `fmt = Dtoa.canonicalFmt` and `IntFit`
(which now validates real bit fields). `T7RoundTrip` exposes
`Matches.readCanonical` and `Matches.parsedCanonical` using
`Dtoa.canonicalFmt_ok`, and `CDiff` no longer injects a token table into
serializer memory.

Final checks: `lake build` passed (300 jobs); `check_axioms` checked
23,292 theorems across 298 modules; `c2lean.py --check` passed; all four
C testers passed; `cdiff.py --members-only` (806 cases), `--stack-only`
(194 cases), crafted direct-DTOA `wr` comparisons (compact, pretty,
pretty+defaults, GLB flags), and 717 generated writer cases, 260 direct
serializer cases, and 36,260 non-writer differential cases passed with 0
mismatches. Removed the obsolete `T7DtoaTable`/`RealOracle` compatibility layer from the
proof imports. The 5 largest generated writer models exceed the MiniC interpreter budget
when run in full; all 5 were compared C/spec directly with 0 mismatches, and
reduced documents containing each model's exact real-value lists passed the
C/MiniC/spec comparison for compact and pretty flags. Removing the obsolete
checked-table compatibility layer leaves 23,275 theorems across 297 modules
in the axiom audit. A full
`cdiff.py --n 1 --writer-minic-all` run timed out at 900 s because large
generated writer documents are slow under the MiniC interpreter; the
crafted direct writer cases exercise the same real-token path.

Next: commit the Phase 0 and Phase 1 checkpoints in logical chunks
(excluding `formal/.lake`), then continue with the remaining full
differential campaign or further proof cleanup.

## 2026-12-31 Phase 0 baseline checkpoint

The working tree is green again. Fixed `T7SerResult`/`T7SerTop` for the
4,000,000,000 allocator guard and strengthened the returned output block
with its stack bound and freshness. Implemented `T7WriteRefines` with
`Matches`, `valFits`, `finite_eq_valNonfinite` and `PublicWrite.refines`;
added the missing `T7DtoaTable` import to `T7RoundTrip`; and added
`T7DtoaTotal` to `GlTF.lean` so the axiom audit reaches all 298 modules.

Checks: `lake build` passed; `check_axioms` checked 23,211 theorems across
298 modules; `c2lean.py --check` passed; all four C testers passed;
`cdiff.py --members-only` 806 cases, `--stack-only` 194 cases and
`--dtoa-only --n 200000` 226,780 + 56 probes all had 0 mismatches.

Next: run the full `cdiff.py --n 1000`, commit the Phase 0 checkpoint in
logical chunks, then start Phase 1 (direct DTOA integration into the
serializer instead of the external `.dtoa` token-table step).

Phase 1 preparation (2026-12-31): `BufState` now carries `stack_eq`
(stack blocks other than `b`/`nn` match `m0`), `AppendPost.stack_frame`
proves appends preserve stack blocks, and `SerCtx` carries the caller
`StackPrefix` with `SerCtx.stack_prefix : StackPrefix m (depth+2)`.
`SerScratch.nested`/`top` and the top-level stringifier theorems carry
the stack prefix. Build and axiom audit passed (23,254 theorems, 298
modules).

## 2026-12-30 decimal formatter verification

Universal MiniC refinement of `tg3json__dtoa_c` (372) is complete.
See `GlTF.C.Proofs.Dtoa.call_correct` in
`formal/GlTF/C/Proofs/T7DtoaTotal.lean` and the Decimal formatter
section in `formal/README.md`. The theorem covers all 64-bit patterns,
a valid 64-byte output range at any offset, and five available stack
slots. It proves the return pointer, at most 49 bytes written, and the
caller frame after stack restoration. Finite inputs satisfy `Write.FmtOk`.
NaN and signed infinity have explicit tokens that render as JSON null.

`Dtoa.run_total`, `Dtoa.run_correct` and `Dtoa.validate_iff` connect the
result to the executable checker. (Superseded by the Phase 1 checkpoint
above.) At this point the serializer still modeled its formatter call via
the external token operation; the writer proof used
`Printable.ofChecked`, `Matches.readChecked` and `Matches.parsedChecked`
with table coverage. The independent formatter theorem needs no table.

The Lean build passed and the audit checked 23,176 theorems across
298 modules. The four C testers passed. Previous hosted and freestanding
standalone campaigns passed 1,028,658 finite round trips each.
The focused comparison covered 226,780 C/Lean reference/Python cases,
56 direct C/MiniC comparisons and table validation tests.

## 2026-12-30 public memory writer checkpoint

The T7 C-writer checklist below is complete for the documented input
domain. The model writer occupies IDs through 370. In `formal/GlTF/C/Proofs/` see

- `T7Root.lean` for `Model.callFunc_model` (367). This covers all fourteen
  direct arrays, metadata, raw extensions and the three root extension
  arrays. It preserves supplied raw lights, sources and emitters.
- `T7Overlay.lean` for typed material, node and scene updates. The
  ownership proofs cover insertion, reuse, replacement and failures.
- `T7WriteRefines.lean` for `PublicWrite.refines` (368). It covers compact
  and pretty JSON, GLB32/64, allocation failures, overflow and nonfinite
  rejection. `T7Public.lean` covers invalid arguments.
- `T7RoundTrip.lean` for `Matches.read` and `Matches.parsed`, connecting a
  successful result to the normalized model and conditional T6 parse.

The build and axiom audit passed for 22,194 theorems in 265 modules.
All four C testers and the translator check passed. The differential
run passed 59,695 cases, including 1,716 public C/MiniC/spec writer
comparisons and 3,002 larger C/spec writer comparisons.

The precise hypotheses are in `formal/README.md`. The variadic diagnostic
formatter remains outside MiniC. The
proof uses a finite token table and an error sink. It assumes readable
model data and suitable size bounds. It does not prove global leak
freedom, unconditional parse success or that every parsed model meets
all writer preconditions. Never hand-edit `Gen.lean`.

All following checkpoints and to-do lists are historical.

## 2026-12-30 buffer, buffer view and accessor checkpoint (historical)

Translated and proved the three record writers and their helpers through
339. See `formal/README.md` for assumptions and the following entry points
under `GlTF.C.Proofs.Convert.Record`.

- 331 — `ModelBuffer.callFunc_buffer` and `ModelBuffer.call_buffer`
- 332 — `View.callFunc_buffer_view` and `View.call_view`
- 333 — `Accessor.callFunc_accessor` and `Accessor.call_accessor`

The sparse records use 334–336, type dispatch uses 337 and embedded
URIs use 338–339. The full build and axiom audit passed (21,265 theorems
in 217 modules). All four C testers and the translator check passed.
The subsequent JSON formatter change removed the locale requirement.
All four testers now run without a locale skip. The new binary64 digit
generator uses integer arithmetic and still falls under `FmtOk`.
The serializer checkpoint's differential suite
passed 59,497 cases with `--n 1000`, including all 608 focused cases.

Next, append `tg3__serialize_image` as 340. Reuse the field and cleanup
rules in `T7Record` and `T7Fields`. Check the image writer's field order,
especially the position of extras relative to bufferView. Samplers and
textures follow. The public writer theorem remains open.

## 2026-12-30 asset checkpoint (historical)

Function 330, `tg3__serialize_asset`, is translated and proved against
`Write.wAsset`. See `T7Asset.lean` for `Asset.run`, `Asset.call` and
`Asset.callFunc_asset`. The composable `Obj.optionalString` proof covers
310 and preserves the caller's object representation. The translator
passes a member address for the read-only by-value string in 310.
See formal/README.md for representation and ownership assumptions.

The full Lean build passed. The axiom audit checked 21,054 theorems
across 205 modules. The translator check and all four C testers passed
with the comma-decimal locale check skipped. The differential suite
passed all 59,259 cases, including 370 focused cases (68 new for assets).

Next, translate and prove `tg3__serialize_buffer` as 331. Cover explicit
URI precedence, the byte length fallback, and the embedded base64 path.
Account for both temporary allocations and their cleanup. Continue with
buffer views and the other serializers listed in section 3. The public
writer theorem remains open.

## 2026-12-30 writer options checkpoint (historical)

Function 329, `tg3_write_options_init`, is translated and proved.
`WriterOptions.call` covers initialization at an arbitrary valid offset.
`WriterOptions.call_null` covers the no-op. The corresponding top-level
theorems are `callFunc_init` and `callFunc_null` in T7Options. The exact
default bytes are specified in formal/GlTF/C/WriteOptions.lean.

The full build and axiom audit passed (21,017 theorems, 204 modules).
The translator check and four C testers passed. The comma-decimal locale
check was skipped. The differential suite passed 59,191 cases with
`--n 1000`, including all 302 cases in `--members-only`.

Next, start the per-object serializers in section 3 below. Append new
function IDs starting at 330. The public C writer theorem remains open.

## 2026-12-30 helper checkpoint (historical)

The seven remaining translated helpers (315, 322, 324–328) now have
Lean proofs. Coverage extends through 328. See formal/README.md for the
contracts and limitations, and T7TextureSpec for the connection to the
model writer. The earlier checkpoints below are historical.

The full Lean build and axiom audit passed (20,991 theorems across 202
modules). The translator check and all four C testers passed, with the
comma-decimal locale check skipped. Focused differential tests passed
296 member cases and 194 stack cases. Run them with
`python3 formal/tools/cdiff.py --members-only` and `--stack-only`.

Next, translate and prove tg3_write_options_init, then tackle per-object
serializers. Composition will need ownership of the modified parent
around the extension child updated by 315 and 322. The current extras
contract assumes a fresh extensions map, and lookup allows at most one
empty name per input stream. The public C writer theorem remains open.

## 2026-12-29 checkpoint

The allocator blocker is resolved and T7Stack is built. The original
handoff below is historical. See formal/README.md for current coverage.
Functions 300–314, 316–321 and 323 have Lean proofs. The full build and
axiom audit passed (20,651 theorems across 193 modules). The C tests,
translator check, 58,889 differential cases and 194 focused stack cases passed.

Next, strengthen `Extension.call` in T7Extension for 315 and 322. It proves the
returned object after cleanup. Also carry forward the caller stack prefix,
the field key and array input, and bounds on the returned object's owned
blocks. Use ObjectEffect.frame and ObjectEffect.origin from T7Object,
then compose ScalarInit.set_call and NumberKind.serialize. Continue with
324–328, write options, per-object serializers and the public writer.
No end-to-end C writer theorem yet.

## Original handoff

- Mandatory `goal.md` work (T2–T6 plus T7 specification) is complete; repo previously built cleanly with ~20,407 theorems / 184 modules.
- T7 C-side proofs are complete through function id 299 (`T7Serialization`, `T7SerTop`, `T7JsonTake`, etc.).
- C translator support for stack-using callees was extended:
  - `Stmt.callS` / `restoreStack` / `stackBlockBase` in `GlTF/C/Semantics.lean`.
  - `ExS.callS`, `ExS.callS_any`, `ExS.callS_dst` in `GlTF/C/Logic.lean`.
  - `.callS` frame handling in `GlTF/C/Frame.lean`.
  - `formal/tools/c2lean.py` emits `.callS` for stack-using callees and rejects expression-level calls to stack-using functions.
  - `formal/GlTF/C/Gen.lean` regenerated with function ids 0–328.
- Refactors already applied to `tiny_gltf_v3.c` and regenerated into `Gen.lean`:
  - `TINYGLTF3_MEMSET` in `tg3_write_options_init` replaced with verified `tg3__zero`.
  - `tg3__json_ensure_object` / `_ext` / `_array` return child pointers instead of using out-params.
  - `tg3__serialize_buffer` prefix changed to pointer literal + `TINYGLTF3_STRLEN`.
  - `tg3__serialize_double` default check simplified to `val == default_val`.
  - Helper bodies rewritten so memory-writing calls bind to locals before branch/return.
- Serializer helper ids 300–328 are in `FUNCTIONS` and translated, but their Lean proofs are still pending:
  - 300–328 include JSON setters/array appenders/ensure helpers, `tg3__serialize_*`, JSON array builders, `tg3__value_to_json`, `tg3__serialize_extras_ext`, and texture-info helpers.
- Existing tests before latest allocator edit: `make -C tests all && make -C tests run` passed; `cd formal && lake build` succeeded.
- Current uncommitted files: `tiny_gltf_v3.c`, `formal/tools/c2lean.py`, `formal/GlTF/C/{Alloc,Semantics,Logic,Frame,Gen}.lean`, `formal/GlTF/C/Proofs/{T4F64Round,T4F64Wrapper}.lean`; untracked `goal.md` and `formal/tools/__pycache__/`.

## Original blocker (resolved)

A recent change added a stack-ID guard to `allocStep`:

```lean
if size > rem ∨ 4294967296 ≤ next ∨ next = allocMetaBlockId ∨
    stackBlockBase ≤ next ∨ (m next).isSome then
```

and changed `Alloc.lean` so `allocStep_success` now returns `id < stackBlockBase`.
The last `lake build` stopped at:

```
GlTF.C.Proofs.T3Arena:489 unsolved goal: next < stackBlockBase
```

because `T3Arena.allocStep_meta` still treats failure as
`size > rem ∨ 4294967295 ≤ next` and omits `stackBlockBase ≤ next`.

Fix either of these ways, then rebuild and update all dependent proofs:

1. **Preferred if retaining stack/heap separation:** update allocator lemmas/specs to use the real guard condition `size > rem ∨ stackBlockBase ≤ next`:
   - `T3Arena.allocStep_meta`, `newBlock_unfold`, arena specs around lines 472/478/531/999/1294.
   - `T4TreeAux.allocStep_some_spec`, `allocStep_cases` (lines ~441/681/926/934).
   - `T4StrBase.Low` / `Low.of_alloc` (`4294967295 ≤ nx` → `stackBlockBase ≤ nx`).
   - `T4StrBuf.sbA_tail`, `T4ParseImpl` `DocLow`/proofs (lines ~55/354/376/457).
   - `T7B64.allocStep_success_block` (needs `stackBlockBase` disjunct and gives `< 4294967295` via omega).
   - `T7Object.allocStep_some_frame` (condition needs `stackBlockBase` disjunct).
   - Check all `4294967295 ≤` allocator conditions; exclude unrelated `extAnswer`/os.length checks.
2. Or temporarily revert the `stackBlockBase` guard in `Semantics.allocStep`, `Alloc.lean`, and the `or` in `T3Arena` if you choose to establish heap/stack non-overlap another way. Do not mix the two representations.

Run `lake build` to catch any remaining proof breakage before writing new T7 proofs.

## Original T7 C-writer checklist (historical)

### 1. General stack/allocation lemmas (`T7Stack`)

Add a new proof module (e.g. `formal/GlTF/C/Proofs/T7Stack.lean`) containing:

- Stack-prefix predicate: caller-owned stack blocks are exactly those allocated before a call and preserved by `restoreStack`.
- Lemmas for `findFreeBlock` on a prefix / fresh high block.
- `.ext (.stack n)` execution: success installs a fresh block `b ≥ stackBlockBase`, `b < stackBlockBase + 65536`, zero contents, length `n`, distinct from heap blocks `< stackBlockBase`.
- `restoreStack m0 m` properties:
  - equals `m` on blocks `< stackBlockBase`;
  - preserves caller-owned stack blocks `x < stackBlockBase + ...` when already present in `m0`;
  - removes newly allocated callee stack blocks absent from `m0`;
  - preserves heap effects (`< stackBlockBase`);
  - preserves allocator metadata/block framing for protected blocks.
- Transfer these properties through `.callS` / `ExS.callS*`, especially:
  - callee may write into caller-provided stack structs (e.g. `tg3__value_to_json(child, &item)`, `tg3__serialize_*` filling parent `o`);
  - callee-local stack `tg3json_value` (24 bytes) is cleaned up on return;
  - caller stack prefix in `BufState`/`SerFrame` remains valid.

### 2. Prove helper ids 300–328

Reuse `T7Tree`, `T7Object`, `T7Array`, `T7JsonTake`, `T7SerBase`, `T7SerLeaf`, `T7SerValue`, `T7SerResult`, `T7SerTop`, `T4ValueFree`, `ExtStep`.

Suggested order and contracts:

- **300–302** `tg3__json_set_int/real/bool`:
  - allocate 24-byte stack `tmp`;
  - call value-init 260/261/259;
  - call `json_set_take_call_dst` (293) / `json_set_take_correct`;
  - on success/failure, stack cleanup removes tmp; return result;
  - failure path consumes/frees `tmp` via 293's `VFreePost`.
- **303** `tg3__json_set_string_n`: stack tmp + 262 (`tg3json_value_init_string_n`) success/fail + 293; propagate failure and return 0.
- **304** `tg3__json_set_string`: `strlen` then `.callS 303`.
- **305–306** `tg3__json_array_append_int/real`: stack tmp + init 260/261 + `json_push_take_call_dst` (294).
- **307** `tg3__json_ensure_object`: call 266 (`tg3json_object_get_mut` -> 265) type check; if absent create object on stack (264 init object) + 293 + lookup again; returns pointer or null; stack cleanup on all paths.
- **309** `tg3__json_ensure_array`: same with 263 init array and type 5.
- **308** `tg3__json_ensure_ext`: stack tmp; call 307 on `"extensions"` (`ptr 4096 4290`), lookup `name`, create object if needed, 293, then 307 again; note `.callS` to 307 with stack cleanup and caller's stack tmp.
- **310–316** scalar serializers:
  - 310 `tg3__serialize_str`: null/empty string skip -> return 1; otherwise call 303.
  - 311 `tg3__serialize_req_str`: null string falls back to literal `""` (`ptr 4096 5375`) and length 0; call 303.
  - 312 `tg3__serialize_int`, 313 `tg3__serialize_uint64`, 314 `tg3__serialize_double`, 316 `tg3__serialize_bool`: default/write_defaults guard; call 300/301/302.
  - 315 `tg3__serialize_ext_int`: negative skip; call 308 ensure extension; call 300.
- **317–319** JSON array builders:
  - 317 `tg3__json_from_double_array`: init array 263; loop count elements; append 306; on failure free array 110 and return 0.
  - 318 `tg3__json_from_int_array`: init array; loop append 305; failure free 110.
  - 319 `tg3__json_from_string_array`: stack tmp; init array; loop over string fields (null skip), init string 262, append 294, failure free array 110; stack cleanup.
- **320–323** array serializers:
  - 320 `tg3__serialize_double_array`, 321 `tg3__serialize_int_array`, 323 `tg3__serialize_string_array`: stack tmp; null/count 0 skip; call 317/318/319; on failure return 0; call 293; cleanup.
  - 322 `tg3__serialize_ext_int_array`: guard; call 308 ensure extension; call 321; cleanup.
- **324** `tg3__value_to_json`:
  - recursive call on array/object children;
  - needs rank/fuel bound (`vfValRank`/depth < 65536) and structural induction on `ValAt`;
  - type tags 0–7:
    - 0 null, 1 bool 259, 2 int 260, 3 real 261, 4 string 262 with null/empty fallback, 5 array 263 + loop 294, 7 object 264 + loop 267, 6/unknown skip return 1, default return 0;
  - single 24-byte stack `item` per invocation; `.callS 324` for children; cleanup; failure paths free output value 110 and child item 110;
  - prove returned `ValAt`/`Write` correspondence and no extra stack leakage.
- **325** `tg3__serialize_extras_ext`:
  - two 24-byte stack locals (`extras`, `item`); if `ee == null` return 1;
  - optional extras value call 324 then 293 `"extras"`;
  - if extensions map nonempty call 307 `"extensions"` then loop over entries: call 324 on each value (field offset 16), call 267 to set key (literal fallback key at 5375), free item on failure;
  - optional `extras` string field: call 303 with string ptr/len;
  - failure cleanup/free paths; stack cleanup.
- **326–328** texture info serializers:
  - 326 `tg3__serialize_texture_info`: stack `o`; negative index skip return 1; init object 264; set `"index"` (literal 4397) via 300; if ok set `"texCoord"` via 312 (key literal 4403, default 0, write_defaults); if ok call 325 extras; if ok call 293 into parent; on failure free `o` 110 and return 0; success return 1; stack cleanup.
  - 327 `tg3__serialize_normal_texture_info`: same plus `"scale"` via 314 key literal 93, default f64 bits `4607182418800017408` (1.0), write_defaults; extras field is offset 16.
  - 328 `tg3__serialize_occlusion_texture_info`: same with `"strength"` literal 4412, default 1.0; extras field offset 16.

### 3. `tg3_write_options_init` and remaining serializer C code

- Move `tg3_write_options_init` into `FUNCTIONS` (it currently uses verified `tg3__zero`), regenerate `Gen.lean`, prove its body against option defaults.
- Remove `goto fail` from per-object serializers in `tiny_gltf_v3.c` (refactor to structured failure returns preserving behavior; rerun C tests and diff).
- Translate/prove per-object serializers in `formal/GlTF/C/Proofs`:
  - asset, buffer, bufferView, accessor (with sparse), image, sampler, texture, material/PBR, mesh/primitive/attributes, node, skin, animation/channel/sampler, camera/ortho/perspective, scene, lights/audio, file/thumbnail, etc.
  - Expand `tg3__serialize_model` macro/call structure; ensure stack frame and failure cleanup invariants compose.
- Prove `tg3_write_to_memory` (~C line 4987 and later):
  - `tg3_write_options_init`, `tg3__serialize_model`, non-finite tree check, stringify call, GLB path, error pushes, output buffer ownership/`out_len`;
  - cover success and all failure paths, allocation/free ownership, and result matches specification `Write.write`/`Write.dump` where in scope.
- Verify remaining helper `tg3__json_tree_has_nonfinite` (295) integration with writer and GLB writer helpers as needed.

### 4. Final hygiene and verification

- Run C tests after every C change:
  ```sh
  make -C tests all && make -C tests run
  ```
- Regenerate `Gen.lean` only via:
  ```sh
  python3 formal/tools/c2lean.py
  ```
- From `formal/`:
  ```sh
  lake build
  python3 tools/c2lean.py --check
  python3 tools/cdiff.py --n 1000
  lake env lean tools/check_axioms.lean
  ```
- Confirm no `sorry`, `native_decide`, `bv_decide`, Mathlib.
- Confirm all stated theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Update `formal/README.md` status table/trust boundary/update log.
- Remove `formal/tools/__pycache__/` and any scratch artifacts; verify `git status` / `git diff` staged intended files only.
- Do not commit `formal/.lake/`.
- Preserve existing function ids; append new translated functions to `FUNCTIONS`.

## Key files / APIs

- C source: `tiny_gltf_v3.c` (helper functions ~3887–4310, per-object serializers ~4310–5078, `tg3_write_to_memory` ~4987).
- Translator/generated: `formal/tools/c2lean.py`, `formal/GlTF/C/Gen.lean` (ids 300–328 bodies near lines 2409–2635).
- Semantics: `formal/GlTF/C/Semantics.lean` (`Stmt.callS`, `restoreStack`, `stackBlockBase = 4000000000`, `findFreeBlock`, `extStep`, `.callS` execution ~972).
- Logic: `formal/GlTF/C/Logic.lean` (`ExS.callS` ~443, `callS_any`, `callS_dst`).
- Frame: `formal/GlTF/C/Frame.lean` (`Stmt.writes`, `execStmt_frame`).
- Proofs:
  - `T7JsonTake.lean`: `json_set_take_correct`, `json_push_take_correct`, `json_set_take_call_dst`, `json_push_take_call_dst`.
  - `T7Tree.lean`: `ValAt`, `ReservePost`, value-init contracts (`value_init_int_correct`, `value_init_real_correct`, `value_init_bool_correct`, `value_init_string_n_correct`, `value_init_string_n_fail`, `value_init_object_correct`, `value_init_array_correct`).
  - `T7Object.lean`: `ObjStorage`, `ObjListAt`, `object_set_take_correct`, `objGetMutN_call`.
  - `T7Array.lean`: `ArrayStorage`, `array_append_take_correct`.
  - `T7SerBase.lean`: `SerFrame`, `BufState`, serializer append helpers, `LeafPost`.
  - `T7SerTop.lean`: existing two-block stack pattern (`serMPre`, stack `stackBlockBase`/`+1`, `serMkCtx`, `serCore_seq`).
  - `T4ValueFree.lean`: `VFreePost`, `ValW`, `value_free_call`, `VFrame`.
  - `ExtStep.lean`: `exs_alloc_dst`, ext contracts; stack `.ext` lemmas still missing.
  - `T5Lookup.lean`: reusable `object_get_in_ev`/`object_get_mut_n_in_ev` lookup contracts.
- New `T7Stack.lean` to create for general stack-prefix/callS lemmas.

## Original resuming prompt (superseded)

```text
Resume work in /home/syoyo/work/tinygltf (formal project under formal/). Read resume.md first, then formal/README.md, goal.md, and the T7 proof modules.

Current state: T2–T6 and T7 specification proofs are complete. T7 C proofs are complete through id 299. Ids 300–328 are translated in formal/GlTF/C/Gen.lean, and Stmt.callS/restoreStack stack cleanup is implemented in Semantics/Logic/Frame plus c2lean.py. The serializer helpers in tiny_gltf_v3.c were refactored for translatability and stack usage.

Immediate task: the last lake build failed at GlTF/C/Proofs/T3Arena.lean:489 because allocStep now rejects `stackBlockBase ≤ next`, while T3Arena.allocStep_meta and several other allocator lemmas still use the old failure condition `4294967295 ≤ next`. Fix the allocator/stack guard consistently across Alloc.lean, T3Arena.lean, T4TreeAux.lean, T4StrBase.lean, T4StrBuf.lean, T4ParseImpl.lean, T7B64.lean, and T7Object.lean, then run `lake build` until clean.

Next: create formal/GlTF/C/Proofs/T7Stack.lean with general stack-prefix / findFreeBlock / `.ext (.stack n)` / restoreStack / `.callS` lemmas. Then prove ids 300–328 using T7Tree/T7Object/T7Array/T7JsonTake/T4ValueFree/T7SerBase/T7SerTop and T5Lookup. Prove `tg3__value_to_json` recursively by rank/fuel, then `tg3__serialize_extras_ext` and texture info helpers 326–328. Then move `tg3_write_options_init` into FUNCTIONS, remove goto fail from per-object serializers, translate/prove all per-object serializers and `tg3_write_to_memory`, including GLB/error/output paths and `tg3__json_tree_has_nonfinite`.

Preserve C behavior; after any C change run `make -C tests all && make -C tests run`, regenerate Gen.lean with `python3 formal/tools/c2lean.py` (never hand-edit), and keep existing function ids stable by appending new functions to FUNCTIONS. Final checks:
  make -C tests all && make -C tests run
  cd formal && lake build
  python3 formal/tools/c2lean.py --check
  python3 tools/cdiff.py --n 1000
  lake env lean tools/check_axioms.lean
No sorry/native_decide/bv_decide/Mathlib. Update formal/README.md and remove formal/tools/__pycache__ before finishing.
```
