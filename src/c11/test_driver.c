/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#include "c11_primitives.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    /* 1. Overlapping memmove (dst > src, backward copy required) */
    uint8_t b1[8] = {10, 20, 30, 40, 50, 60, 70, 80};
    vc_safe_memmove(b1 + 2, b1, 5);
    const uint8_t exp1[8] = {10, 20, 10, 20, 30, 40, 50, 80};
    assert(memcmp(b1, exp1, 8) == 0);

    /* 2. Overlapping memmove (dst < src, forward copy) */
    uint8_t b2[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    vc_safe_memmove(b2, b2 + 3, 5);
    const uint8_t exp2[8] = {4, 5, 6, 7, 8, 6, 7, 8};
    assert(memcmp(b2, exp2, 8) == 0);

    /* 3. Checked i32 addition boundaries (no signed overflow UB) */
    int32_t res = 0;
    assert(vc_checked_add_i32(INT32_MAX, 0, &res) && res == INT32_MAX);
    assert(!vc_checked_add_i32(INT32_MAX, 1, &res));
    assert(vc_checked_add_i32(INT32_MIN, 0, &res) && res == INT32_MIN);
    assert(!vc_checked_add_i32(INT32_MIN, -1, &res));
    assert(vc_checked_add_i32(-12345, 54321, &res) && res == 41976);

    /* 4. Ring buffer FIFO & full/empty rejection */
    uint8_t storage[3] = {0, 0, 0};
    vc_ringbuf_t rb = {storage, 3, 0, 0};
    uint8_t v = 0;
    assert(!vc_ringbuf_pop(&rb, &v));
    assert(vc_ringbuf_push(&rb, 0xAA));
    assert(vc_ringbuf_push(&rb, 0xBB));
    assert(vc_ringbuf_push(&rb, 0xCC));
    assert(!vc_ringbuf_push(&rb, 0xDD));
    assert(vc_ringbuf_pop(&rb, &v) && v == 0xAA);
    assert(vc_ringbuf_push(&rb, 0xDD));
    assert(vc_ringbuf_pop(&rb, &v) && v == 0xBB);
    assert(vc_ringbuf_pop(&rb, &v) && v == 0xCC);
    assert(vc_ringbuf_pop(&rb, &v) && v == 0xDD);
    assert(!vc_ringbuf_pop(&rb, &v));

    /* 5. TLV bounds-checked slice read */
    const uint8_t pkt[6] = {0x42, 0x00, 0x03, 0xDE, 0xAD, 0xBE};
    uint8_t tag = 0;
    const uint8_t *val = NULL;
    size_t vlen = 0;
    assert(vc_tlv_read_slice(pkt, 6, &tag, &val, &vlen));
    assert(tag == 0x42 && vlen == 3 && val[0] == 0xDE && val[2] == 0xBE);
    const uint8_t bad_pkt[4] = {0x42, 0x00, 0x05, 0x01};
    assert(!vc_tlv_read_slice(bad_pkt, 4, &tag, &val, &vlen));

    printf("VC01_C11_DRIVER_PASS\n");
    return 0;
}
