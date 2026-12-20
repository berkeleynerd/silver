/* Test-only GNU ld --wrap observer. This adapter has a single thread.
   Count by byte size, without treating the address as a typed object. */
#include <stdio.h>
#include <stddef.h>

extern void *__real_memcpy(void *, const void *, size_t);
static size_t large, metadata;

void *__wrap_memcpy(void *dest, const void *src, size_t bytes) {
    if (bytes == 129072) ++large;
    if (bytes == 19208) ++metadata;
    return __real_memcpy(dest, src, bytes);
}

__attribute__((destructor))
static void report_counts(void) {
    fprintf(stderr, "COPIES %zu %zu\n", large, metadata);
}
