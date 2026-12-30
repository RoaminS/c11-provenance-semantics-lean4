/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#include "c11_primitives.h"

void vc_safe_memmove(uint8_t *dst, const uint8_t *src, size_t n) {
    if (n == 0 || dst == src) {
        return;
    }
    /* Compare within same object / via uintptr_t ordering to pick safe copy direction. */
    uintptr_t d_addr = (uintptr_t)dst;
    uintptr_t s_addr = (uintptr_t)src;
    if (d_addr < s_addr) {
        for (size_t i = 0; i < n; ++i) {
            dst[i] = src[i];
        }
    } else {
        for (size_t i = n; i > 0; --i) {
            dst[i - 1] = src[i - 1];
        }
    }
}

bool vc_checked_add_i32(int32_t a, int32_t b, int32_t *out) {
    if (out == NULL) {
        return false;
    }
    int64_t wide = (int64_t)a + (int64_t)b;
    if (wide < (int64_t)INT32_MIN || wide > (int64_t)INT32_MAX) {
        return false;
    }
    *out = (int32_t)wide;
    return true;
}

bool vc_ringbuf_push(vc_ringbuf_t *rb, uint8_t val) {
    if (rb == NULL || rb->buf == NULL || rb->cap == 0 || rb->len >= rb->cap) {
        return false;
    }
    size_t tail = (rb->head + rb->len) % rb->cap;
    rb->buf[tail] = val;
    rb->len += 1;
    return true;
}

bool vc_ringbuf_pop(vc_ringbuf_t *rb, uint8_t *out) {
    if (rb == NULL || rb->buf == NULL || rb->cap == 0 || rb->len == 0 || out == NULL) {
        return false;
    }
    *out = rb->buf[rb->head];
    rb->head = (rb->head + 1) % rb->cap;
    rb->len -= 1;
    return true;
}

bool vc_tlv_read_slice(const uint8_t *buf, size_t buf_len, uint8_t *tag_out,
                       const uint8_t **val_out, size_t *val_len_out) {
    if (buf == NULL || tag_out == NULL || val_out == NULL || val_len_out == NULL) {
        return false;
    }
    if (buf_len < 3) {
        return false;
    }
    uint8_t tag = buf[0];
    size_t vlen = ((size_t)buf[1] << 8) | (size_t)buf[2];
    if (vlen > buf_len - 3) {
        return false;
    }
    *tag_out = tag;
    *val_out = buf + 3;
    *val_len_out = vlen;
    return true;
}
