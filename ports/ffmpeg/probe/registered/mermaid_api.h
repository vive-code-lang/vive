/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_MERMAID_API_H
#define VIVE_FFPROBE_MERMAID_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool ff_vive_mermaid_append(uint64_t, const uint8_t *, size_t);
bool ff_vive_mermaid_append_chunk(uint64_t, uint8_t *, size_t, uint64_t);
bool ff_vive_mermaid_clear(uint64_t);
bool ff_vive_mermaid_closed(uint64_t, uint64_t);
bool ff_vive_mermaid_first_edge(uint64_t, uint64_t *);
bool ff_vive_mermaid_flush(uint64_t, uint64_t);
bool ff_vive_mermaid_missing_id(uint64_t, uint64_t);
bool ff_vive_mermaid_relation(uint64_t, uint64_t);
bool ff_vive_mermaid_remember(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_mermaid_reset(uint64_t);
bool vive_ffprobe_mermaid_closing(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t *result);
bool vive_ffprobe_mermaid_document(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_ffprobe_mermaid_field(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, const uint8_t *p9, size_t n9, const uint8_t *p10, size_t n10, const uint8_t *p11, size_t n11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t x20, uint64_t *result);
bool vive_ffprobe_mermaid_opening(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t *result0, uint64_t *result1, uint64_t *result2);
#endif
