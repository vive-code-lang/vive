/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavutil/cpu.h"
#include "libswresample/resample.h"

extern bool vive_swr_fir_float(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_4_0_0(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_4_0_5(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_4_1_0(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_4_1_5(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_8_1_0(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
extern bool vive_fixed_8_1_5(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
typedef bool (*Entry)(const uint8_t *, size_t, const uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);

typedef struct {
    ResampleContext ctx;
    int (*stock)(ResampleContext *, void *, const void *, int, int);
    int count, unit, taps, linear, profile;
    Entry generic, fixed;
    size_t source_len, bank_len, output_len;
    uint8_t *source, *bank, *output;
} Case;

typedef struct { uint64_t used, index, fraction; } Cursor;
static volatile uint64_t observer;

static uint64_t now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC_RAW, &t));
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static uint8_t *aligned_bytes(size_t len) {
    void *out;
    assert(!posix_memalign(&out, 64, len));
    return out;
}

static void fill(uint8_t *data, size_t bytes, int unit, int period) {
    for (size_t i = 0; i < bytes / unit; ++i) {
        double value = ((int)(i * 17 % period) - period / 2) / (period + 0.75);
        if (unit == 8) memcpy(data + i * unit, &value, 8);
        else {
            float sample = (float)value;
            memcpy(data + i * unit, &sample, 4);
        }
    }
}

static Case prepare(int cpu, int id) {
    Case c = {0};
    c.count = id % 2 ? 128 : 1;
    c.profile = id & 2 ? 5 : 0;
    int kind = id / 4;
    c.taps = kind == 0 ? 8 : 32;
    c.unit = kind == 2 ? 8 : 4;
    c.linear = kind != 0;
    static const Entry fixed[] = {vive_fixed_4_0_0, vive_fixed_4_0_5, vive_fixed_4_1_0, vive_fixed_4_1_5, vive_fixed_8_1_0, vive_fixed_8_1_5};
    c.generic = vive_swr_fir_float;
    c.fixed = fixed[kind * 2 + (id & 2 ? 1 : 0)];
    c.source_len = (c.count + c.count / 32 + c.taps + 4) * c.unit;
    c.bank_len = (2 + c.linear) * c.taps * c.unit;
    c.output_len = c.count * c.unit;
    c.source = aligned_bytes(c.source_len);
    c.bank = aligned_bytes(c.bank_len);
    c.output = aligned_bytes(c.output_len);
    fill(c.source, c.source_len, c.unit, 131);
    fill(c.bank, c.bank_len, c.unit, 251);
    c.ctx.filter_bank = c.bank;
    c.ctx.filter_length = c.ctx.filter_alloc = c.taps;
    c.ctx.phase_count = 2;
    c.ctx.src_incr = 113;
    c.ctx.dst_incr_div = 2;
    c.ctx.dst_incr_mod = c.linear ? 2 : 0;
    c.ctx.format = c.unit == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP;
    av_force_cpu_flags(c.profile ? cpu : 0);
    swri_resample_dsp_init(&c.ctx);
    c.stock = c.linear ? c.ctx.dsp.resample_linear : c.ctx.dsp.resample_common;
    return c;
}

static Cursor call(Case *c, int arm) {
    Cursor out;
    int fraction = c->linear ? 37 : 0;
    if (arm == 0) {
        c->ctx.index = 0;
        c->ctx.frac = fraction;
        out.used = c->stock(&c->ctx, c->output, c->source, c->count, 1);
        out.index = c->ctx.index;
        out.fraction = c->ctx.frac;
    } else {
        bool ok = (arm == 1 ? c->generic : c->fixed)(c->source, c->source_len, c->bank, c->bank_len,
            c->output, c->output_len, c->count, c->taps, c->taps, 2, 0, fraction, 113,
            2, c->linear ? 2 : 0, c->linear, 0, c->unit, c->profile,
            &out.used, &out.index, &out.fraction);
        assert(ok);
    }
    return out;
}

static uint64_t sample(Case *c, int arm, int reps, const Cursor *expected, const uint8_t *bytes) {
    uint64_t sum = 0, start = now();
    for (int i = 0; i < reps; ++i) {
        Cursor out = call(c, arm);
        sum += out.used + out.index + out.fraction;
    }
    uint64_t elapsed = now() - start;
    observer ^= sum;
    assert(sum == (expected->used + expected->index + expected->fraction) * reps);
    assert(!memcmp(c->output, bytes, c->output_len));
    return elapsed;
}

int main(void) {
    int cpu = av_get_cpu_flags();
    assert(cpu > 0);
    Case cases[12];
    Cursor expected[12];
    uint8_t *gold[12];
    for (int id = 0; id < 12; ++id) {
        cases[id] = prepare(cpu, id);
        Case *c = &cases[id];
        expected[id] = call(c, 0);
        gold[id] = aligned_bytes(c->output_len);
        memcpy(gold[id], c->output, c->output_len);
        memset(c->output, 0xa5, c->output_len);
        Cursor v = call(c, 1);
        if (v.used != expected[id].used || v.index != expected[id].index ||
            v.fraction != expected[id].fraction || memcmp(c->output, gold[id], c->output_len)) {
            fprintf(stderr, "different stock result at shape %d\n", id);
            return 2;
        }
        v = call(c, 2);
        assert(v.used == expected[id].used && v.index == expected[id].index && v.fraction == expected[id].fraction && !memcmp(c->output, gold[id], c->output_len));
        fprintf(stderr, "case=%d cpu_mask=%d callback=%p input=%p bank=%p output=%p bytes=%zu "
            "cursor=%llu,%llu,%llu\n", id, cpu, (void *)c->stock, (void *)c->source, (void *)c->bank,
            (void *)c->output, c->output_len, (unsigned long long)v.used,
            (unsigned long long)v.index, (unsigned long long)v.fraction);
    }
    puts("block,position,id,count,taps,width,linear,profile,arm,reps,elapsed_ns");
    for (int block = -2; block < 24; ++block) {
        for (int j = 0; j < 12; ++j) {
            int id = (5 * j + block + 12) % 12;
            Case *c = &cases[id];
            int reps = 32768 / (c->count * c->taps);
            if (reps < 32) reps = 32;
            for (int position = 0; position < 2; ++position) {
                int arm = (position + id + block + 2) % 2;
                uint64_t ns = sample(c, arm + 1, reps, &expected[id], gold[id]);
                printf("%d,%d,%d,%d,%d,%d,%d,%d,%s,%d,%llu\n", block, position, id, c->count,
                    c->taps, c->unit * 8, c->linear, c->profile, arm ? "fixed" : "generic",
                    reps, (unsigned long long)ns);
            }
        }
    }
    for (int id = 0; id < 12; ++id) { free(cases[id].source); free(cases[id].bank); free(cases[id].output); free(gold[id]); }
    return 0;
}
