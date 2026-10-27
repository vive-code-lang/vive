/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "reader.h"
#include "checked.h"
#include <limits.h>

static const char *read_traf(struct MovFile *m, struct MovView traf,
                             uint64_t moof, uint64_t *implicit)
{
    struct MovTrack *track = NULL;
    uint64_t base = 0, duration = 0, size = 0, flags = 0, clock = 0;
    unsigned stream = 0;
    bool ran = false;

    for (size_t cursor = 0; cursor < traf.size;) {
        struct MovBox box;
        if (!mov_next(traf, &cursor, &box)) return "invalid traf child";
        struct MovView v = box.data;
        if (box.tag == MOV_TAG('t','f','h','d')) {
            uint32_t id;
            uint64_t found, mode, explicit_base;
            if (track || !mov_field(v, 4, &id)) return "invalid tfhd";
            while (stream < m->tracks && m->track[stream].id != id) ++stream;
            if (stream == m->tracks) return "unknown fragment track";
            track = &m->track[stream];
            if (!vive_mov_tfhd(v.data, v.size, track->default_duration, track->default_size,
                               track->default_flags, &found, &mode, &explicit_base,
                               &duration, &size, &flags)) return "unsupported tfhd";
            base = mode == 1 ? explicit_base : mode == 2 ? moof : *implicit;
            clock = track->fragment_clock;
        } else if (box.tag == MOV_TAG('t','f','d','t')) {
            if (!track || ran || !vive_mov_tfdt(v.data, v.size, &clock)) return "invalid tfdt";
        } else if (box.tag == MOV_TAG('t','r','u','n')) {
            uint64_t mask, count, delta, first_flags, start, width, position;
            if (!track || !vive_mov_trun(v.data, v.size, &mask, &count, &delta, &first_flags, &start, &width) ||
                count > MOV_MAX_PACKETS - m->packets || !vive_mov_data_offset(base, delta, &position))
                return "invalid trun";
            for (uint64_t i = 0; i < count; ++i) {
                uint64_t d, n, f, composition, next_pos, next_dts, pts, key;
                uint64_t initial = !i && (mask & 4) ? first_flags : flags;
                if (!vive_mov_fragment_sample(v.data, v.size, mask, start + i*width,
                                              duration, size, initial, &d, &n, &f, &composition) ||
                    !vive_mov_fragment_step(position, n, clock, d, composition, f,
                                            &next_pos, &next_dts, &pts, &key)) return "invalid fragment sample";
                int64_t cts = (int64_t)composition;
                if (cts < 0 && -cts > track->shift) track->shift = -cts;
                if (!mov_add(m, (struct MovPacket){.stream=stream, .position=position, .size=n,
                             .dts=(int64_t)clock, .pts=(int64_t)pts, .duration=d, .key=key,
                             .fragment_cts=!!(mask & 0x800)})) return "too many fragment samples";
                position = next_pos;
                clock = next_dts;
            }
            *implicit = position;
            ran = true;
            track->fragment_clock = clock;
        }
    }
    return track ? NULL : "fragment has no track header";
}

const char *mov_fragment(struct MovFile *m, struct MovView moof, uint64_t position)
{
    uint64_t implicit = position;
    for (size_t cursor = 0; cursor < moof.size;) {
        struct MovBox b;
        if (!mov_next(moof, &cursor, &b)) return "invalid moof child";
        if (b.tag == MOV_TAG('t','r','a','f')) {
            const char *err = read_traf(m, b.data, position, &implicit);
            if (err) return err;
        }
    }
    ++m->fragments;
    return NULL;
}
