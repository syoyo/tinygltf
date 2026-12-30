#include <stddef.h>
#include <stdint.h>

static union {
  uint64_t align;
  unsigned char bytes[512 * 1024];
} test_heap;
static size_t test_heap_used;
static int refuse_alloc;

static void *test_malloc(size_t size) {
  size_t total = (size + sizeof(size_t) + 7u) & ~(size_t)7u;
  if (refuse_alloc || test_heap_used + total > sizeof(test_heap.bytes)) return 0;
  {
    unsigned char *base = test_heap.bytes + test_heap_used;
    *((size_t *)base) = size;
    test_heap_used += total;
    return base + sizeof(size_t);
  }
}

static void *test_realloc(void *ptr, size_t size) {
  unsigned char *old_base;
  size_t old_size;
  unsigned char *new_ptr;
  size_t n;
  size_t i;
  if (!ptr) return test_malloc(size);
  old_base = (unsigned char *)ptr - sizeof(size_t);
  old_size = *((size_t *)old_base);
  new_ptr = (unsigned char *)test_malloc(size);
  if (!new_ptr) return 0;
  n = old_size < size ? old_size : size;
  for (i = 0; i < n; ++i) new_ptr[i] = ((unsigned char *)ptr)[i];
  return new_ptr;
}

static void test_free(void *ptr) {
  (void)ptr;
}

#define TINYGLTF3_NO_STDLIB
#define TINYGLTF3_MALLOC(sz) test_malloc(sz)
#define TINYGLTF3_REALLOC(ptr, sz) test_realloc((ptr), (sz))
#define TINYGLTF3_FREE(ptr) test_free(ptr)
#define TINYGLTF3_IMPLEMENTATION
#include "tiny_gltf_v3.h"

/* Exercise the same null-parser buffer layout as stringify. */
static int check_writer_buffer(void) {
  tg3json__buffer buf = {0};
  char *old;
  size_t cap;
  size_t i;
  refuse_alloc = 1;
  if (!tg3json__buf_append(&buf, "", 0)) return 0;
  if (tg3json__buf_putc(&buf, 'a')) return 0;
  if (buf.data || buf.len || buf.cap) return 0;
  refuse_alloc = 0;
  if (!tg3json__buf_append(&buf, "a\0b", 3)) return 0;
  old = buf.data;
  cap = buf.cap;
  refuse_alloc = 1;
  while (buf.len + 1 < cap) {
    if (!tg3json__buf_putc(&buf, 'x')) return 0;
  }
  if (tg3json__buf_append(&buf, "yz", 2)) return 0;
  if (tg3json__buf_putc(&buf, 'y')) return 0;
  if (buf.data != old || buf.cap != cap || buf.len != cap - 1 ||
      buf.data[buf.len] != 0) return 0;
  refuse_alloc = 0;
  if (!tg3json__buf_append(&buf, "yz", 2)) return 0;
  if (buf.len != cap + 1 || buf.cap <= buf.len ||
      buf.data[0] != 'a' || buf.data[1] != 0 || buf.data[2] != 'b') return 0;
  for (i = 3; i < cap - 1; ++i) if (buf.data[i] != 'x') return 0;
  if (buf.data[cap - 1] != 'y' || buf.data[cap] != 'z' ||
      buf.data[buf.len] != 0) return 0;
  test_free(buf.data);
  return 1;
}

/* Refusal must leave the source tree available for a retry. */
static int check_array_take(void) {
  tg3json_value array, child, item;
  const tg3json_value *first;
  const char *payload;
  tg3json_value_init_array(&array);
  tg3json_value_init_array(&child);
  if (!tg3json_value_init_string_n(&item, "a\0b", 3)) return 0;
  payload = item.u.string.ptr;
  if (!tg3json_array_append_take(&child, &item) || item.type != TG3JSON_NULL) return 0;
  refuse_alloc = 1;
  if (tg3json_array_append_take(&array, &child) || tg3json_array_size(&array) ||
      tg3json_array_size(&child) != 1) return 0;
  refuse_alloc = 0;
  if (!tg3json_array_append_take(&array, &child) || child.type != TG3JSON_NULL) return 0;
  first = tg3json_array_get(&array, 0);
  tg3json_value_init_int(&item, 42);
  refuse_alloc = 1;
  if (tg3json_array_append_take(&array, &item) || item.type != TG3JSON_INT ||
      item.u.integer != 42 || tg3json_array_size(&array) != 1 ||
      tg3json_array_get(&array, 0) != first) return 0;
  refuse_alloc = 0;
  if (!tg3json_array_append_take(&array, &item) || item.type != TG3JSON_NULL ||
      tg3json_array_size(&array) != 2) return 0;
  first = tg3json_array_get(tg3json_array_get(&array, 0), 0);
  if (!first || first->type != TG3JSON_STRING || first->u.string.ptr != payload ||
      first->u.string.len != 3 || payload[1] != 0 || payload[2] != 'b') return 0;
  tg3json_value_free(&array);
  return 1;
}

static int streq(tg3_str s, const char *lit, uint32_t len) {
  uint32_t i;
  if (!s.data || s.len != len) return 0;
  for (i = 0; i < len; ++i) {
    if (s.data[i] != lit[i]) return 0;
  }
  return 1;
}

static int check_diagnostics(void) {
  static const char expected[] = "name: ab -2147483648 4294967295 18446744073709551615 %";
  static const char part[] = {'a', 'b'};
  char large[1100];
  tg3_error_stack errors;
  const tg3_error_entry *entry;
  int ok;
  tg3_error_stack_init(&errors);
  tg3__error_pushf(&errors, NULL, TG3_SEVERITY_ERROR, TG3_ERR_INVALID_VALUE,
                   NULL, "%s: %.*s %d %u %llu %%", "name", 2, part,
                   (-2147483647 - 1), 4294967295u, 18446744073709551615ULL);
  entry = tg3_errors_get(&errors, 0);
  ok = entry && entry->message && tg3__strlen(entry->message) == sizeof(expected) - 1 &&
       !tg3__memcmp(entry->message, expected, sizeof(expected));
  tg3__memset(large, 'x', sizeof(large) - 1);
  large[sizeof(large) - 1] = 0;
  tg3__error_pushf(&errors, NULL, TG3_SEVERITY_ERROR, TG3_ERR_INVALID_VALUE,
                   NULL, "%s %d", large, 12);
  entry = tg3_errors_get(&errors, 1);
  ok = ok && entry && entry->message && tg3__strlen(entry->message) == 1023 &&
       !tg3__memcmp(entry->message, large, 1023);
  tg3_error_stack_free(&errors);
  return ok;
}

int main(void) {
  static const uint8_t json[] =
      "{\"asset\":{\"version\":\"2.0\"},\"nodes\":[{\"name\":\"free\"}]}";
  tg3_model model;
  tg3_error_stack errors;
  tg3_parse_options opts;
  tg3_error_code err;

  if (!check_writer_buffer()) return 5;
  if (!check_array_take()) return 6;
  if (!check_diagnostics()) return 7;
  tg3_error_stack_init(&errors);
  tg3_parse_options_init(&opts);
  err = tg3_parse_auto(&model, &errors, json, (uint64_t)(sizeof(json) - 1),
                       "", 0, &opts);
  if (err != TG3_OK) return 1;
  if (model.nodes_count != 1) return 3;
  if (!streq(model.nodes[0].name, "free", 4)) return 4;
  tg3_model_free(&model);
  tg3_error_stack_free(&errors);
  return 0;
}
