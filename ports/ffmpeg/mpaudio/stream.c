/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "stream.h"

extern bool vive_mpa_prefix(const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t *, uint64_t *);
extern bool vive_mpa_footer(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t *);

static bool discard(FILE *in, uint64_t length)
{
    uint8_t buffer[4096];
    while (length) {
        size_t n = length < sizeof buffer ? (size_t)length : sizeof buffer;
        if (fread(buffer, 1, n, in) != n)
            return false;
        length -= n;
    }
    return true;
}

bool mpa_reader_next(struct MpaReader *r, const uint8_t **packet, size_t *bytes,
                     uint64_t *offset)
{
    if (r->failed)
        return false;
    for (;;) {
        uint64_t kind, extent;
        size_t n = fread(r->packet, 1, 3, r->input);
        if (!n && !ferror(r->input)) {
            *packet = NULL;
            *bytes = 0;
            *offset = r->offset;
            return true;
        }
        if (r->trailer || n != 3)
            break;
        for (;;) {
            if (!vive_mpa_prefix(r->packet, n, r->info, sizeof r->info, &kind, &extent))
                goto failed;
            if (kind)
                break;
            if (fread(r->packet+n, 1, extent-n, r->input) != extent-n)
                goto failed;
            n = (size_t)extent;
        }
        if (kind == 1) {
            if (extent > sizeof r->packet || extent < n)
                break;
            size_t received = n + fread(r->packet+n, 1, extent-n, r->input);
            if (received != extent && (!r->allow_short_audio || ferror(r->input)))
                break;
            extent = received;
            *packet = r->packet;
            *bytes = (size_t)extent;
            *offset = r->offset;
            r->offset += extent;
            return true;
        }
        if (kind == 4) {
            uint8_t foot[10];
            uint64_t checked;
            if (!discard(r->input, extent - n - sizeof foot) ||
                fread(foot, 1, sizeof foot, r->input) != sizeof foot ||
                !vive_mpa_footer(r->packet,n,foot,sizeof foot,&checked))
                break;
        } else if (!discard(r->input, extent - n)) {
            break;
        }
        r->offset += extent;
        r->trailer = kind == 3;
    }
failed:
    r->failed = true;
    return false;
}
