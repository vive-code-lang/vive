/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_packet.h"
#include "libavutil/avutil.h"
#include "libavutil/common.h"
#include "libavutil/mathematics.h"
#include <limits.h>
#include <stdio.h>

/* Supply one access unit with decoded SEI state. Registered stream tests
 * exercise the same callbacks against FFmpeg's real buffers. */
bool vv_avcp_first(uint64_t h) { return true; }
bool vv_avcp_extra(uint64_t h) { return true; }
bool vv_avcp_boundary(uint64_t h, uint64_t *next) { *next = 16; return true; }
bool vv_avcp_combine(uint64_t h, uint64_t next) { return true; }
bool vv_avcp_replay(uint64_t h, uint64_t next) { return true; }
bool vv_avcp_no_output(uint64_t h, uint64_t *size) { *size = 0; return true; }
bool vv_avcp_visit(uint64_t h) { return true; }
bool vv_avcp_output(uint64_t h) { return true; }
typedef struct {
    AVRational rate, time;
    int cpb, dpb, sync, flags;
    int64_t dts, pts, reference;
} Clock;

bool vv_avcp_timing(uint64_t raw, uint64_t *rn, uint64_t *rd, uint64_t *n, uint64_t *d,
                    uint64_t *cpb, uint64_t *dpb, uint64_t *sync)
{
    Clock *c = (Clock *)(uintptr_t)raw;
    *rn = c->rate.num; *rd = c->rate.den; *n = c->time.num; *d = c->time.den;
    *cpb = c->cpb; *dpb = c->dpb; *sync = c->sync;
    return true;
}

bool vv_avcp_publish_timing(uint64_t raw, uint64_t sync, uint64_t cpb, uint64_t dpb, uint64_t flags)
{
    Clock *c = (Clock *)(uintptr_t)raw;
    c->sync = sync; c->cpb = cpb; c->dpb = dpb; c->flags = flags;
    return true;
}

bool vv_avcp_stamps(uint64_t raw, uint64_t *dts, uint64_t *pts, uint64_t *ref)
{
    Clock *c = (Clock *)(uintptr_t)raw;
    *dts = c->dts; *pts = c->pts; *ref = c->reference;
    return true;
}

bool vv_avcp_publish_stamps(uint64_t raw, uint64_t dts, uint64_t pts, uint64_t ref)
{
    Clock *c = (Clock *)(uintptr_t)raw;
    c->dts = dts; c->pts = pts; c->reference = ref;
    return true;
}

static void reference(Clock *c)
{
    AVRational tick = {0, 1};
    if (c->rate.num)
        tick = av_inv_q(av_mul_q(c->rate, (AVRational){2, 1}));
    if (c->cpb < 0)
        c->cpb = c->dpb = c->sync = INT_MIN;
    if (c->flags & 2)
        c->flags &= 1;
    int64_t den = (int64_t)tick.den * c->time.num;
    if (c->sync < 0 || den <= 0)
        return;
    int64_t num = (int64_t)tick.num * c->time.den;
    int64_t removal = av_rescale(c->cpb, num, den);
    if (c->dts != AV_NOPTS_VALUE)
        c->reference = av_sat_sub64(c->dts, removal);
    else if (c->reference != AV_NOPTS_VALUE)
        c->dts = av_sat_add64(c->reference, removal);
    if (c->reference != AV_NOPTS_VALUE && c->pts == AV_NOPTS_VALUE) {
        int64_t display = av_rescale(c->dpb, num, den);
        uint64_t sum = (uint64_t)c->dts + display;
        if (sum == av_sat_add64(c->dts, display))
            c->pts = sum;
    }
    if (c->sync > 0)
        c->reference = c->dts;
}

int main(void)
{
    const AVRational rates[] = {{0, 1}, {25, 1}, {24000, 1001}, {INT_MAX-2, INT_MAX}, {1, INT_MAX}};
    const AVRational times[] = {{1, 1000}, {1, 90000}, {INT_MAX, 1}, {0, 1}, {-1, 2}};
    const int delays[] = {-1, 0, 4, INT_MAX};
    const int64_t stamps[] = {AV_NOPTS_VALUE, INT64_MIN + 1, -10, 0, 9000, INT64_MAX};
    unsigned count = 0;
    for (unsigned a = 0; a < FF_ARRAY_ELEMS(rates); a++)
    for (unsigned b = 0; b < FF_ARRAY_ELEMS(times); b++)
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(delays); i++)
    for (unsigned j = 0; j < FF_ARRAY_ELEMS(delays); j++)
    for (unsigned k = 0; k < FF_ARRAY_ELEMS(stamps); k++)
    for (unsigned l = 0; l < FF_ARRAY_ELEMS(stamps); l++) {
        Clock c = {.rate = rates[a], .time = times[b], .cpb = delays[i], .dpb = delays[j],
            .sync = count & 1, .flags = 0x1000 | (count & 3), .dts = stamps[k],
            .pts = (count % 3 ? AV_NOPTS_VALUE : 17), .reference = stamps[l]};
        Clock expected = c;
        reference(&expected);
        uint64_t next;
        if (!vive_avc_packet_parse((uintptr_t)&c, 16, c.flags, 1, 0, &next) || next != 16 ||
            c.cpb != expected.cpb || c.dpb != expected.dpb || c.sync != expected.sync ||
            c.flags != expected.flags || c.dts != expected.dts ||
            c.pts != expected.pts || c.reference != expected.reference) {
            fprintf(stderr, "Clock mismatch case %u, rate %d/%d, time %d/%d, dts %"PRId64
                    "/%"PRId64", pts %"PRId64"/%"PRId64", reference %"PRId64"/%"PRId64"\n",
                    count, c.rate.num, c.rate.den, c.time.num, c.time.den, c.dts, expected.dts,
                    c.pts, expected.pts, c.reference, expected.reference);
            return 1;
        }
        count++;
    }
    printf("%u Surface/parser timestamp transitions agree with libavutil\n", count);
    return 0;
}
