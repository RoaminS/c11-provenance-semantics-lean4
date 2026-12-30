/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#ifndef C11_PROVENANCE_PRIMITIVES_H
#define C11_PROVENANCE_PRIMITIVES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Overlap-safe byte move matching mathematical slice copy (no memcpy overlap UB). */
void vc_safe_memmove(uint8_t *dst, const uint8_t *src, size_t n);

/* Overflow-checked signed 32-bit addition: never triggers C11 signed overflow UB. */
bool vc_checked_add_i32(int32_t a, int32_t b, int32_t *out);

/* Fixed-capacity bounded ring buffer (zero OOB, zero dynamic allocation). */
typedef struct {
    uint8_t *buf;
    size_t cap;
    size_t head;
    size_t len;
} vc_ringbuf_t;

bool vc_ringbuf_push(vc_ringbuf_t *rb, uint8_t val);
bool vc_ringbuf_pop(vc_ringbuf_t *rb, uint8_t *out);

/* Bounds-checked TLV slice read: validates tag + 2-byte big-endian length within [0, buf_len]. */
bool vc_tlv_read_slice(const uint8_t *buf, size_t buf_len, uint8_t *tag_out,
                       const uint8_t **val_out, size_t *val_len_out);

#endif
