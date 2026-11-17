/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Build the wire records independently and observe every truncated prefix. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/encryption_info.h"
#include "libavutil/mem.h"

static void number(uint64_t x) { fwrite(&x, sizeof(x), 1, stdout); }
static void be(uint8_t *p, uint32_t x)
{
    p[0] = x >> 24; p[1] = x >> 16; p[2] = x >> 8; p[3] = x;
}
static void emit(uint8_t *p, size_t n)
{
    number(p != NULL); number(n);
    if (p) fwrite(p, n, 1, stdout);
    av_free(p);
}

static void packets(void)
{
    const unsigned widths[][3] = {{0,0,0}, {1,0,1}, {16,8,3}, {17,33,8}};
    uint8_t raw[176];
    for (unsigned c = 0; c < sizeof(widths) / sizeof(*widths); c++) {
        unsigned ks = widths[c][0], vs = widths[c][1], n = widths[c][2];
        size_t end = 24 + ks + vs + n * 8;
        be(raw, 0x63656e63); be(raw + 4, 0x80000001); be(raw + 8, 0xff);
        be(raw + 12, ks); be(raw + 16, vs); be(raw + 20, n);
        for (size_t i = 24; i < end + 3; i++) raw[i] = (uint8_t)(i * 29);
        for (size_t size = 0; size <= end + 3; size++) {
            AVEncryptionInfo *p = av_encryption_info_get_side_data(raw, size);
            number(p != NULL);
            if (!p) continue;
            AVEncryptionInfo *clone = av_encryption_info_clone(p);
            number(clone && clone != p);
            p->scheme = 19;
            if (ks) p->key_id[0] ^= 255;
            if (vs) p->iv[0] ^= 255;
            if (n) p->subsamples[0].bytes_of_clear_data ^= UINT32_MAX;
            size_t length = 0;
            uint8_t *out = av_encryption_info_add_side_data(clone, &length);
            emit(out, length);
            av_encryption_info_free(clone); av_encryption_info_free(p);
        }
    }
    memset(raw, 255, 24);
    number(av_encryption_info_get_side_data(raw, 24) != NULL);
    number(av_encryption_info_get_side_data(NULL, SIZE_MAX) != NULL);
}

static void lists(void)
{
    uint8_t raw[160] = {0};
    be(raw, 3);
    size_t end = 4;
    const unsigned dims[][4] = {{0,0,0,0}, {7,3,9,5}, {16,0,16,14}};
    for (int k = 0; k < 3; k++) {
        for (int j = 0; j < 4; j++) be(raw + end + 4 * j, dims[k][j]);
        end += 16;
        unsigned amount = dims[k][0] + dims[k][1] * dims[k][2] + dims[k][3];
        for (unsigned j = 0; j < amount; j++) raw[end++] = (uint8_t)(k * 79 + j);
    }
    for (size_t len = 0; len <= end + 4; len++) {
        AVEncryptionInitInfo *p = av_encryption_init_info_get_side_data(raw, len);
        number(p != NULL);
        if (p) {
            size_t size = 0;
            uint8_t *out = av_encryption_init_info_add_side_data(p, &size);
            emit(out, size);
        }
        av_encryption_init_info_free(p);
    }
    memset(raw + 4, 255, 16);
    number(av_encryption_init_info_get_side_data(raw, sizeof(raw)) != NULL);
    number(av_encryption_init_info_get_side_data(NULL, SIZE_MAX) != NULL);
    size_t size = 0;
    uint8_t *empty = av_encryption_init_info_add_side_data(NULL, &size);
    emit(empty, size);
}

static void refusals(void)
{
    AVEncryptionInfo huge = { .subsample_count = UINT32_MAX };
    AVEncryptionInitInfo top = { .system_id_size = UINT32_MAX };
    size_t size = 0x718e;
    uint8_t *out = av_encryption_info_add_side_data(&huge, &size);
    emit(out, size);
    out = av_encryption_init_info_add_side_data(&top, &size);
    emit(out, size);
    huge.subsample_count = 1;
    top.system_id_size = 0;
    av_max_alloc(1);
    out = av_encryption_info_add_side_data(&huge, &size);
    emit(out, size);
    out = av_encryption_init_info_add_side_data(&top, &size);
    emit(out, size);
    number(av_encryption_info_alloc(3, 2, 4) != NULL);
    number(av_encryption_init_info_alloc(16, 2, 16, 4) != NULL);
    av_max_alloc(64);
    number(av_encryption_info_alloc(3, 65, 4) != NULL);
    number(av_encryption_init_info_alloc(16, 2, 65, 4) != NULL);
    av_max_alloc(INT_MAX);
    av_encryption_info_free(NULL);
    av_encryption_init_info_free(NULL);
}

/* These allocation failures dereference a missing key vector in FFmpeg
 * 8.1.1. Run this mode against the checked build. */
static int key_array_edges(void)
{
    AVEncryptionInitInfo *p = av_encryption_init_info_alloc(0, 3, 0, 1);
    if (!p || p->key_ids || p->num_key_ids != 3) return 1;
    size_t size = 0;
    uint8_t *data = av_encryption_init_info_add_side_data(p, &size);
    AVEncryptionInitInfo *copy = av_encryption_init_info_get_side_data(data, size);
    if (!copy || copy->key_ids || copy->key_id_size || copy->num_key_ids != 3)
        return 1;
    av_free(data);
    av_encryption_init_info_free(copy);
    av_encryption_init_info_free(p);
    av_max_alloc(sizeof(AVEncryptionInitInfo));
    p = av_encryption_init_info_alloc(3, 5000, 16, 7);
    av_max_alloc(INT_MAX);
    if (p) {
        av_encryption_init_info_free(p);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--key-array-edges"))
        return key_array_edges();
    packets();
    lists();
    refusals();
    return ferror(stdout);
}
