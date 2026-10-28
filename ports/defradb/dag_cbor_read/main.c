// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "read.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static bool index_arg(const char *s, uint64_t *index) {
    if (s[0] != '[' || s[1] < '0' || s[1] > '9') return false;
    char *end;
    errno = 0;
    uintmax_t n = strtoumax(s + 1, &end, 10);
    if (errno || n > UINT64_MAX || strcmp(end, "]") != 0) return false;
    *index = (uint64_t)n;
    return true;
}

static void hex(const uint8_t *data, uint64_t size) {
    for (uint64_t i = 0; i < size; ++i) printf("%02x", (unsigned)data[i]);
}

static bool inspect(const uint8_t *data, size_t size, int steps, char **path) {
    uint64_t at = 0, end;
    if (!vive_cbor_item_end(data, size, 0, &end) || end != size) return false;
    bool cid = false;
    for (int i = 0; i < steps; ++i) {
        const char *s = path[i];
        uint64_t index;
        if (s[0] == '.') {
            if (!vive_cbor_map_value(data, size, at, (const uint8_t *)(s + 1),
                                     strlen(s + 1), &at, &end)) return false;
        } else if (index_arg(s, &index)) {
            if (!vive_cbor_array_value(data, size, at, index, &at, &end)) return false;
        } else if (strcmp(s, "@cbor") == 0) {
            if (!vive_cbor_embedded_value(data, size, at, &at, &end)) return false;
        } else if (strcmp(s, "@42") == 0 && i + 1 == steps) {
            cid = true;
        } else return false;
    }

    uint64_t kind, arg, head, frame = 0, frame_len = 0;
    if (!vive_cbor_read_head(data, size, at, &kind, &arg, &head)) return false;
    if (cid && !vive_cbor_link_frame(data, size, at, &frame, &frame_len)) return false;
    printf("%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t", at, head, end);
    if (cid) {
        printf("cid\t");
        hex(data + frame, frame_len);
    } else if (kind < 2) {
        printf("int\t");
        if (kind == 0) printf("%" PRIu64, arg);
        else if (arg == UINT64_MAX) printf("-18446744073709551616");
        else printf("-%" PRIu64, arg + 1);
    } else if (kind < 4) {
        printf("%s\t", kind == 2 ? "bytes" : "text");
        hex(data + head, arg);
    } else if (kind < 7) {
        static const char *const kinds[] = {"array", "map", "tag"};
        printf("%s\t%" PRIu64, kinds[kind - 4], arg);
    } else {
        static const char *const simple[] = {"false", "true", "null"};
        printf("simple\t%s", simple[arg - 20]);
    }
    putchar('\n');
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fputs("usage: defra-inspect BLOCK [.key | '[index]' | @cbor | @42 ...]\n", stderr);
        return 2;
    }
    FILE *file = fopen(argv[1], "rb");
    if (!file) { perror(argv[1]); return 2; }
    if (fseek(file, 0, SEEK_END) != 0) { perror(argv[1]); fclose(file); return 2; }
    long length = ftell(file);
    if (length < 0 || fseek(file, 0, SEEK_SET) != 0) {
        perror(argv[1]); fclose(file); return 2;
    }
    size_t size = (size_t)length;
    uint8_t *data = malloc(size ? size : 1);
    bool read_ok = data && fread(data, 1, size, file) == size;
    fclose(file);
    if (!read_ok) { fputs("could not read block\n", stderr); free(data); return 2; }
    bool ok = inspect(data, size, argc - 2, argv + 2);
    free(data);
    if (!ok) fputs("invalid block or path\n", stderr);
    return ok ? 0 : 1;
}
