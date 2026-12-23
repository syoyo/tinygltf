/*
 * fuzz_validate_c.c — libFuzzer harness for the validator seam.
 *
 * Parses arbitrary input, then asserts that the verified core predicates
 * (tg3__indices_ok / tg3__ranges_ok) agree with the message-producing
 * wrappers, and re-runs validation on the parsed model with no arena behind
 * the error stack (the hand-built-model path) under ASan/UBSan.
 *
 * Build:  make fuzz_validate_c
 * Run:    ./fuzz_validate_c corpus/ -max_len=65536
 */
#include "../../../tiny_gltf_v3.c"

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

static const uint64_t FUZZ_MEMORY_BUDGET = 64ULL * 1024 * 1024;

static void check_model(tg3_model *model) {
  tg3_error_stack errors;
  tg3__parse_ctx ctx;
  uint32_t i;

  /* 1. the pure predicates and the reporting wrappers must agree */
  tg3_error_stack_init(&errors);
  TINYGLTF3_MEMSET(&ctx, 0, sizeof(ctx));
  ctx.errors = &errors;
  ctx.arena = model->arena_;
  if (tg3__indices_ok(model) != tg3__validate_indices(&ctx, model)) {
    abort();
  }
  if (tg3__ranges_ok(model) != tg3__validate_resources(&ctx, model)) {
    abort();
  }
  /* messages pushed by the wrappers must be readable */
  for (i = 0; i < errors.count; ++i) {
    const char *msg = errors.entries[i].message;
    if (msg) {
      size_t len = TINYGLTF3_STRLEN(msg);
      if (len == 0 || len > 4096) abort();
    }
  }
  tg3_error_stack_free(&errors);

  /* 2. the same model validated with no arena behind the error stack */
  {
    tg3_arena *saved = model->arena_;
    model->arena_ = NULL;
    tg3_error_stack_init(&errors);
    (void)tg3_validate(model, TG3_STRICT, &errors);
    for (i = 0; i < errors.count; ++i) {
      const char *msg = errors.entries[i].message;
      if (msg) {
        size_t len = TINYGLTF3_STRLEN(msg);
        if (len == 0 || len > 4096) abort();
      }
    }
    tg3_error_stack_free(&errors);
    model->arena_ = saved;
  }

  /* 3. writing a parsed model must succeed or fail cleanly (no non-finite
   *    number can come out of parsing, so this must be TG3_OK) */
  {
    tg3_error_stack errors2;
    tg3_write_options wopts;
    uint8_t *out = NULL;
    uint64_t out_size = 0;
    tg3_error_stack_init(&errors2);
    tg3_write_options_init(&wopts);
    wopts.pretty_print = 0;
    if (tg3_write_to_memory(model, &errors2, &out, &out_size, &wopts) == TG3_OK) {
      if (!out || out_size == 0) abort();
      tg3_write_free(out, &wopts);
    } else if (out) {
      abort();
    }
    tg3_error_stack_free(&errors2);
  }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  tg3_model model;
  tg3_error_stack errors;
  tg3_parse_options opts;

  if (size == 0) return 0;

  tg3_error_stack_init(&errors);
  tg3_parse_options_init(&opts);
  opts.memory.memory_budget = FUZZ_MEMORY_BUDGET;

  (void)tg3_parse(&model, &errors, data, (uint64_t)size, "", 0, &opts);
  check_model(&model);
  tg3_model_free(&model);
  tg3_error_stack_free(&errors);
  return 0;
}
