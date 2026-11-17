/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <lv2/core/lv2.h>
#include <lv2/urid/urid.h>
#include <lv2/atom/atom.h>
#include <lv2/buf-size/buf-size.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>

enum Role { AUDIO_IN, AUDIO_OUT, GAIN, BIAS, METER, ATOM_IN, ATOM_OUT, CV_OPTIONAL, OPTIONAL, INVALID };
typedef struct Spec { const char *name; const enum Role *roles; unsigned count; } Spec;
typedef struct Instance {
    const Spec *spec;
    void **data;
    LV2_URID sequence, chunk;
    uint64_t cursor;
    int active;
} Instance;

static void trace(const char *fmt, ...)
{
    const char *path = getenv("VIVE_LV2_TRACE");
    if (!path) return;
    FILE *file = fopen(path, "a");
    if (!file) return;
    va_list args;
    va_start(args, fmt);
    vfprintf(file, fmt, args);
    va_end(args);
    fputc('\n', file);
    fclose(file);
}

static LV2_Handle instantiate(const LV2_Descriptor *, double, const char *, const LV2_Feature *const *);
static void connect(LV2_Handle, uint32_t, void *);
static void activate(LV2_Handle);
static void run(LV2_Handle, uint32_t);
static void deactivate(LV2_Handle);
static void cleanup(LV2_Handle);
#include "fixture_registry.h"

static LV2_Handle instantiate(const LV2_Descriptor *d, double rate, const char *path,
                              const LV2_Feature *const *features)
{
    const Spec *spec = &specs[d - descriptors];
    LV2_URID_Map *map = NULL;
    LV2_URID_Unmap *unmap = NULL;
    unsigned supported = 0;
    int has_extension = 0;
    for (size_t i = 0; features[i]; i++) {
        const LV2_Feature *feature = features[i];
        if (!strcmp(feature->URI, LV2_URID__map)) { map = feature->data; supported |= 1; }
        if (!strcmp(feature->URI, LV2_URID__unmap)) { unmap = feature->data; supported |= 2; }
        if (!strcmp(feature->URI, LV2_BUF_SIZE__powerOf2BlockLength)) supported |= 4;
        if (!strcmp(feature->URI, LV2_BUF_SIZE__fixedBlockLength)) supported |= 8;
        if (!strcmp(feature->URI, LV2_BUF_SIZE__boundedBlockLength)) supported |= 16;
        has_extension |= !strcmp(feature->URI, "urn:vive:missing-feature");
    }
    trace("instantiate %s rate=%.0f features=%u", spec->name, rate, supported);
    if (!strcmp(spec->name, "fail") || supported != 31 ||
        (!strcmp(spec->name, "unsupported") && !has_extension)) return NULL;
    LV2_URID id = map->map(map->handle, "urn:vive:fixture:a");
    LV2_URID other = map->map(map->handle, "urn:vive:fixture:b");
    const char *back = unmap->unmap(unmap->handle, id);
    if (!id || other == id || map->map(map->handle, "urn:vive:fixture:a") != id ||
        !back || strcmp(back, "urn:vive:fixture:a") || unmap->unmap(unmap->handle, 0) ||
        unmap->unmap(unmap->handle, UINT32_MAX)) return NULL;
    Instance *s = calloc(1, sizeof(*s));
    s->spec = spec;
    s->data = calloc(spec->count, sizeof(void *));
    s->sequence = map->map(map->handle, LV2_ATOM__Sequence);
    s->chunk = map->map(map->handle, LV2_ATOM__Chunk);
    return s;
}
static void connect(LV2_Handle h, uint32_t port, void *data) { ((Instance *)h)->data[port] = data; }
static void activate(LV2_Handle h)
{
    Instance *s = h;
    s->active = 1;
    trace("activate %s", s->spec->name);
}
static void run(LV2_Handle h, uint32_t n)
{
    Instance *s = h;
    const Spec *spec = s->spec;
    unsigned ni = 0, no = 0;
    float *in[spec->count], *out[spec->count];
    float gain = 1.f, bias = 0.f;
    int ok = s->active;
    for (unsigned i = 0; i < spec->count; i++) {
        void *p = s->data[i];
        switch (spec->roles[i]) {
        case AUDIO_IN: in[ni++] = p; break;
        case AUDIO_OUT: out[no++] = p; break;
        case GAIN: gain = *(float *)p; break;
        case BIAS: bias = *(float *)p; break;
        case METER: *(float *)p = (float)n; break;
        case ATOM_IN: {
            const LV2_Atom_Sequence *seq = p;
            ok &= seq && seq->atom.size == sizeof(LV2_Atom_Sequence_Body) && seq->atom.type == s->sequence;
            break;
        }
        case ATOM_OUT: {
            LV2_Atom_Sequence *seq = p;
            ok &= seq && seq->atom.size == 9624 && seq->atom.type == s->chunk;
            if (seq) seq->atom.size = 0;
            break;
        }
        case OPTIONAL: case CV_OPTIONAL: ok &= p == NULL; break;
        case INVALID: ok = 0; break;
        }
    }
    trace("run %s n=%u alias=%d gain=%a bias=%a ok=%d", spec->name, n,
          ni && no && in[0] == out[0], (double)gain, (double)bias, ok);
    for (uint32_t j = 0; j < n; j++) {
        float frame[spec->count];
        for (unsigned i = 0; i < ni; i++) frame[i] = in[i][j];
        for (unsigned i = 0; i < no; i++) {
            float sample = ni ? frame[(i + 1) % ni] : ((int)((s->cursor + j) % 17) - 8) / 16.f;
            out[i][j] = (sample * gain + bias) + (float)i * .125f;
        }
    }
    s->cursor += n;
}
static void deactivate(LV2_Handle h)
{
    Instance *s = h;
    trace("deactivate %s active=%d", s->spec->name, s->active);
    s->active = 0;
}
static void cleanup(LV2_Handle h)
{
    Instance *s = h;
    trace("cleanup %s active=%d", s->spec->name, s->active);
    free(s->data); free(s);
}
LV2_SYMBOL_EXPORT const LV2_Descriptor *lv2_descriptor(uint32_t i)
{
    return i < sizeof(descriptors) / sizeof(*descriptors) ? &descriptors[i] : NULL;
}
