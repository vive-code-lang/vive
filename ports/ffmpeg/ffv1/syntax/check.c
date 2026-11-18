/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Stock and registered entry points share the input, never decoder state. */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/crc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavcodec/ffv1.h"
#include "stock_writer.h"

void stock_ff_init_range_encoder(RangeCoder *, uint8_t *, int);
void stock_ff_init_range_decoder(RangeCoder *, const uint8_t *, int);
void stock_ff_build_rac_states(RangeCoder *, int, int);
int stock_ff_rac_terminate(RangeCoder *, int);
int stock_ff_ffv1_get_symbol(RangeCoder *, uint8_t *, int);
int stock_ff_ffv1_read_extra_header(FFV1Context *);
int stock_ff_ffv1_parse_header(FFV1Context *, RangeCoder *, uint8_t *);
int stock_ff_ffv1_read_quant_tables(RangeCoder *, int16_t [MAX_CONTEXT_INPUTS][256]);

int ff1_check_formats(void);

static const int adapt = 0.05 * (1LL << 32);
static char current[128];
static int compared[4][2];
#define CHECK(cond) do { if (!(cond)) { fprintf(stderr, "%s: %s (line %d)\n", current, #cond, __LINE__); exit(1); } } while (0)

typedef struct {
    RangeCoder c;
    uint8_t state[CONTEXT_SIZE];
    /* Space on both sides also permits a physically padded, logically truncated record. */
    uint8_t bytes[16384];
} Writer;

static uint8_t *data(Writer *w) { return w->bytes + AV_INPUT_BUFFER_PADDING_SIZE; }

static void begin(Writer *w)
{
    memset(w, 0, sizeof(*w));
    memset(w->state, 128, sizeof(w->state));
    stock_ff_init_range_encoder(&w->c, data(w), sizeof(w->bytes) - 2 * AV_INPUT_BUFFER_PADDING_SIZE);
    stock_ff_build_rac_states(&w->c, adapt, 248);
}

static void field(Writer *w, int value) { put_symbol(&w->c, w->state, value, 0); }

static int finish(Writer *w, int crc, uint32_t ref)
{
    int n = stock_ff_rac_terminate(&w->c, 0);
    if (crc) {
        unsigned v = av_crc(av_crc_get_table(AV_CRC_32_IEEE), ref, data(w), n);
        AV_WL32(data(w) + n, v ^ (ref ? 0x8CD88196 : 0));
        n += 4;
    }
    return n;
}

static void start_readers(RangeCoder c[2], uint8_t *src, int n)
{
    memset(c, 0, 2 * sizeof(*c));
    stock_ff_init_range_decoder(&c[0], src, n);
    stock_ff_build_rac_states(&c[0], adapt, 248);
    ff_init_range_decoder(&c[1], src, n);
    ff_build_rac_states(&c[1], adapt, 248);
    CHECK(!memcmp(&c[0], &c[1], sizeof(*c)));
}

typedef struct {
    int version, micro, coder, color, depth, chroma, hs, vs, alpha;
    int nx, ny, tables, ec, intra, flt;
    int bins[5], bad_plane, bad_transition, custom_initial;
} Header;

static const Header base = {
    .version=3, .micro=4, .coder=1, .depth=10, .chroma=1, .hs=1, .vs=1, .alpha=1,
    .nx=2, .ny=3, .tables=2, .ec=1, .intra=1, .bins={3,2,1,1,1},
    .bad_plane=-1, .bad_transition=-1, .custom_initial=1,
};

/* Each axis partitions [0, 128) into bins. Emit an impossible run after a
 * valid first run in bad_plane, leaving a partially populated quant table. */
static int write_table(Writer *w, const Header *h)
{
    int contexts = 1;
    for (int axis = 0; axis < 5; axis++) {
        uint8_t state[CONTEXT_SIZE];
        int bins = h->bins[axis];
        memset(state, 128, sizeof(state));
        if (axis == h->bad_plane) {
            put_symbol(&w->c, state, 4, 0);
            put_symbol(&w->c, state, 123, 0);
            return -1;
        }
        for (int j = 0; j < bins; j++)
            put_symbol(&w->c, state, 128 * (j + 1) / bins - 128 * j / bins - 1, 0);
        contexts *= 2 * bins - 1;
        if (contexts > 32768) return -1;
    }
    return (contexts + 1) / 2;
}

static void write_model(Writer *w, const Header *h)
{
    field(w, h->coder);
    if (h->coder == AC_RANGE_CUSTOM_TAB)
        for (int i = 1; i < 256; i++) {
            int next = i == h->bad_transition ? 0 : 1 + (37 * i) % 255;
            put_symbol(&w->c, w->state, next - w->c.one_state[i], 1);
        }
}

static void write_layout(Writer *w, const Header *h)
{
    field(w, h->color);
    if (h->version) field(w, h->depth);
    put_rac(&w->c, w->state, h->chroma);
    field(w, h->hs);
    field(w, h->vs);
    put_rac(&w->c, w->state, h->alpha);
}

static int make_frame(Writer *w, const Header *h)
{
    begin(w);
    field(w, h->version);
    write_model(w, h);
    write_layout(w, h);
    return finish(w, 0, 0);
}

static int make_extra(Writer *w, const Header *h)
{
    begin(w);
    field(w, h->version);
    if (h->version > 2) field(w, h->micro);
    write_model(w, h);
    write_layout(w, h);
    field(w, h->nx - 1);
    field(w, h->ny - 1);
    field(w, h->tables);
    int count = 1;
    for (int i = 0; i < h->tables && i < MAX_QUANT_TABLES; i++) {
        count = write_table(w, h);
        if (count < 0) break;
    }
    if (count > 0 && h->tables <= MAX_QUANT_TABLES) {
        uint8_t models[CONTEXT_SIZE][CONTEXT_SIZE];
        memset(models, 128, sizeof(models));
        for (int i = 0; i < h->tables; i++) {
            put_rac(&w->c, w->state, h->custom_initial);
            if (h->custom_initial)
                for (int j = 0; j < count; j++)
                    for (int k = 0; k < CONTEXT_SIZE; k++)
                        put_symbol(&w->c, models[k], ((7*i + j + 11*k) % 19) - 9, 1);
        }
    }
    if (h->version > 2) {
        field(w, h->ec);
        if (h->version > 3 || h->micro >= 3) field(w, h->intra);
        if (h->version == 4 && h->micro >= 4) field(w, h->flt);
    }
    return finish(w, h->version > 2, h->ec >= 2 ? 0x7a8c4079 : 0);
}

typedef struct {
    int lines, level;
    char text[512];
} Log;

static Log *capture;

static void note(void *ctx, int level, const char *fmt, va_list args)
{
    size_t used = strlen(capture->text);
    int n = vsnprintf(capture->text + used, sizeof(capture->text) - used, fmt, args);
    CHECK(n >= 0 && (size_t)n < sizeof(capture->text) - used);
    capture->level = level;
    capture->lines++;
}

typedef struct { FFV1Context f; AVCodecContext av; Log log; } Instance;

static void seed(Instance *i, const Header *h, int previous, int prior, int skip)
{
    memset(i, 0, sizeof(*i));
    FFV1Context *f = &i->f;
    f->avctx = &i->av;
    f->width = f->height = 64;
    f->version = previous;
    f->micro_version = 27;
    f->combined_version = 31;
    f->ec = 9;
    f->intra = 7;
    f->flt = 0;
    f->packed_at_lsb = 3;
    f->use32bit = 7;
    f->pix_fmt = AV_PIX_FMT_NONE;
    i->av.debug = FF_DEBUG_PICT_INFO;
    i->av.bits_per_raw_sample = h->depth;
    i->av.skip_alpha = skip;
    f->colorspace = h->color;
    f->chroma_h_shift = h->hs;
    f->chroma_v_shift = h->vs;
    f->chroma_planes = h->chroma;
    f->transparency = h->color == 0 && skip ? 0 : h->alpha;
    f->plane_count = prior ? 2 + f->transparency : 0;
    if (prior == 2) f->chroma_h_shift++;
    memset(f->quant_tables, 0x61, sizeof(f->quant_tables));
    memset(f->context_count, 0x12, sizeof(f->context_count));
    memset(f->state_transition, 0x5a, sizeof(f->state_transition));
}

static void compare_instances(Instance i[2], int status[2], int expect, int kind)
{
    CHECK(status[0] == status[1]);
    if (expect >= 0) CHECK((status[0] >= 0) == expect);
    CHECK(!memcmp(&i[0].log, &i[1].log, sizeof(Log)));
    for (int t = 0; t < MAX_QUANT_TABLES; t++) {
        FFV1Context *a = &i[0].f, *b = &i[1].f;
        CHECK(a->context_count[t] == b->context_count[t]);
        CHECK(!!a->initial_states[t] == !!b->initial_states[t]);
        if (a->initial_states[t]) {
            size_t bytes = a->context_count[t] * sizeof(*a->initial_states[t]);
            CHECK(!memcmp(a->initial_states[t], b->initial_states[t], bytes));
            av_freep(&a->initial_states[t]);
            av_freep(&b->initial_states[t]);
        }
    }
    i[0].f.avctx = i[1].f.avctx = NULL;
    CHECK(!memcmp(&i[0].av, &i[1].av, sizeof(i[0].av)));
    CHECK(!memcmp(&i[0].f, &i[1].f, sizeof(i[0].f)));
    compared[kind][status[0] < 0]++;
}

static void extra_case(const char *what, Writer *w, const Header *h, int n, int expect)
{
    static Instance i[2];
    int ret[2];
    snprintf(current, sizeof(current), "%s extra v%d.%d bytes=%d", what, h->version, h->micro, n);
    for (int j = 0; j < 2; j++) {
        seed(&i[j], h, 1, 0, 0);
        /* Distinguish each decoded field from its old value on partial exits. */
        i[j].f.ac = 17;
        i[j].f.colorspace = 23;
        i[j].f.chroma_h_shift = i[j].f.chroma_v_shift = 11;
        i[j].f.chroma_planes = i[j].f.transparency = 6;
        i[j].f.plane_count = 8;
        i[j].f.num_h_slices = i[j].f.num_v_slices = 19;
        i[j].f.quant_table_count = 3;
        i[j].av.bits_per_raw_sample = 13;
        i[j].av.debug = (h->ec & 1) ? FF_DEBUG_PICT_INFO : 0;
        i[j].av.extradata = data(w);
        i[j].av.extradata_size = n;
        capture = &i[j].log;
        ret[j] = j ? ff_ffv1_read_extra_header(&i[j].f) : stock_ff_ffv1_read_extra_header(&i[j].f);
    }
    compare_instances(i, ret, expect, 0);
}

static void frame_case(const char *what, Writer *w, const Header *h, int n, int previous, int prior, int skip, int expect)
{
    static Instance i[2];
    int ret[2];
    RangeCoder c[2];
    uint8_t state[2][CONTEXT_SIZE];
    snprintf(current, sizeof(current), "%s frame v%d coder=%d n=%d prev=%d prior=%d skip=%d",
             what, h->version, h->coder, n, previous, prior, skip);
    start_readers(c, data(w), n);
    memset(state, 128, sizeof(state));
    for (int j = 0; j < 2; j++) {
        seed(&i[j], h, previous, prior, skip);
        capture = &i[j].log;
        ret[j] = j ? ff_ffv1_parse_header(&i[j].f, &c[j], state[j])
                   : stock_ff_ffv1_parse_header(&i[j].f, &c[j], state[j]);
    }
    CHECK(!memcmp(&c[0], &c[1], sizeof(*c)));
    CHECK(!memcmp(state[0], state[1], CONTEXT_SIZE));
    compare_instances(i, ret, expect, 1);
}

static void quant_case(const char *what, Writer *w, int n, int expect)
{
    int16_t tables[2][MAX_CONTEXT_INPUTS][256];
    RangeCoder c[2];
    snprintf(current, sizeof(current), "%s quant bytes=%d", what, n);
    start_readers(c, data(w), n);
    memset(tables, 0x5a, sizeof(tables));
    int a = stock_ff_ffv1_read_quant_tables(&c[0], tables[0]);
    int b = ff_ffv1_read_quant_tables(&c[1], tables[1]);
    CHECK(a == b);
    if (expect >= 0) CHECK((a >= 0) == expect);
    CHECK(!memcmp(tables[0], tables[1], sizeof(tables[0])));
    CHECK(!memcmp(&c[0], &c[1], sizeof(*c)));
    compared[2][a < 0]++;
}

static void symbol_case(Writer *w)
{
    static const int values[] = {0, 1, -1, 9, -263, 1024, -65535, INT_MAX};
    int n;
    begin(w);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); i++)
        put_symbol(&w->c, w->state, values[i], 1);
    /* 32 consecutive exponent bits exceed the maximum representation. */
    put_rac(&w->c, w->state, 0);
    for (int i = 0; i < 32; i++) put_rac(&w->c, w->state + 1 + FFMIN(i,9), 1);
    n = finish(w, 0, 0);
    RangeCoder c[2];
    uint8_t states[2][CONTEXT_SIZE];
    memset(states, 128, sizeof(states));
    strcpy(current, "signed symbols and out-of-range exponent");
    start_readers(c, data(w), n);
    for (unsigned i = 0; i <= FF_ARRAY_ELEMS(values); i++) {
        int a = stock_ff_ffv1_get_symbol(&c[0], states[0], 1);
        int b = ff_ffv1_get_symbol(&c[1], states[1], 1);
        int invalid = i == FF_ARRAY_ELEMS(values);
        CHECK(a == b && a == (invalid ? AVERROR_INVALIDDATA : values[i]));
        CHECK(!memcmp(&c[0], &c[1], sizeof(*c)));
        CHECK(!memcmp(states[0], states[1], sizeof(states[0])));
        compared[3][invalid]++;
    }
}

static void quant_cases(Writer *w)
{
    for (int axis = 0; axis < 5; axis++)
        for (int bins = 1; bins <= 128; bins++) {
            Header h = base;
            for (int j = 0; j < 5; j++) h.bins[j] = j == axis ? bins : 1;
            begin(w);
            write_table(w, &h);
            quant_case("all run counts and axes", w, finish(w, 0, 0), 1);
        }
    for (int axis = 0; axis < 5; axis++) {
        Header h = base;
        h.bad_plane = axis;
        begin(w);
        write_table(w, &h);
        quant_case("partial run", w, finish(w, 0, 0), 0);
    }
    Header h = base;
    h.bins[0] = 128; h.bins[1] = 65;
    begin(w);
    write_table(w, &h);
    quant_case("context product over 32768", w, finish(w, 0, 0), 0);
    h = base;
    begin(w);
    write_table(w, &h);
    int n = finish(w, 0, 0);
    for (int cut = 0; cut <= n; cut++) quant_case("truncated", w, cut, -1);
}

static void frame_cases(Writer *w)
{
    Header h = base;
    for (int ver = 0; ver <= 1; ver++)
        for (int coder = 0; coder <= 2; coder++) {
            h.version = ver; h.coder = coder;
            int n = make_frame(w, &h);
            for (int skip = 0; skip <= 1; skip++)
                for (int prior = 0; prior <= 2; prior++)
                    frame_case("parameter change", w, &h, n, 0, prior, skip, prior != 2);
            for (int cut = 0; cut <= n; cut++)
                frame_case("truncated", w, &h, cut, 1, 0, 0, -1);
        }
    h.version = 1; h.coder = AC_RANGE_CUSTOM_TAB;
    for (int i = 1; i < 256; i += 127) {
        h.bad_transition = i;
        frame_case("invalid transition", w, &h, make_frame(w, &h), 1, 0, 0, 0);
    }
    h = base; h.version = 0; h.hs = 5;
    frame_case("invalid shift", w, &h, make_frame(w, &h), 1, 0, 0, 0);
    h = base;
    frame_case("invalid frame version", w, &h, make_frame(w, &h), 1, 0, 0, 0);
    frame_case("global header already parsed", w, &h, 0, 2, 0, 0, 1);
}

static void extra_cases(Writer *w)
{
    Header h;
    const int micro[] = {0, 2, 3, 4, 9, 65535};
    for (int v = 2; v <= 4; v++)
        for (unsigned m = 0; m < (v == 2 ? 1 : FF_ARRAY_ELEMS(micro)); m++)
            for (int coder = 0; coder <= 2; coder++)
                for (int ec = 0; ec <= 2; ec++) {
                    h = base;
                    h.version = v; h.micro = micro[m]; h.coder = coder; h.ec = ec;
                    h.custom_initial = m % 2;
                    h.chroma = coder % 2; h.alpha = ec % 2; h.flt = 1;
                    int n = make_extra(w, &h);
                    extra_case("bounded versions", w, &h, n, 1);
                    if (v >= 3 && ec == 2) {
                        data(w)[n-1] ^= 0x80;
                        extra_case("corrupt CRC", w, &h, n, 0);
                    }
                }
    h = base;
    int n = make_extra(w, &h);
    for (int cut = 0; cut < n; cut++) extra_case("truncated", w, &h, cut, -1);
    for (int err = 0; err < 11; err++) {
        h = base;
        switch (err) {
        case 0: h.version = 1; break;
        case 1: h.version = 5; break;
        case 2: h.micro = 65536; break;
        case 3: h.hs = 5; break;
        case 4: h.vs = 5; break;
        case 5: h.nx = 65; break;
        case 6: h.ny = 65; break;
        case 7: h.nx = h.ny = 33; break;
        case 8: h.tables = 0; break;
        case 9: h.tables = MAX_QUANT_TABLES + 1; break;
        case 10: h.bad_plane = 3; break;
        }
        extra_case("invalid header field", w, &h, make_extra(w, &h), 0);
    }
    h = base;
    h.version = 4; h.micro = 4; h.coder = 2; h.bad_transition = 127;
    extra_case("global custom transition wraps", w, &h, make_extra(w, &h), 1);
    h = base; h.tables = MAX_QUANT_TABLES;
    extra_case("maximum table count", w, &h, make_extra(w, &h), 1);
}

int main(void)
{
    Writer w;
    const uint16_t endian = 0x0100;
    CHECK(*(const uint8_t *)&endian == HAVE_BIGENDIAN);
    printf("target byte order: %s\n", HAVE_BIGENDIAN ? "big" : "little");
    av_log_set_callback(note);
    symbol_case(&w);
    quant_cases(&w);
    frame_cases(&w);
    extra_cases(&w);
    const char *names[] = {"global headers", "frame headers", "quantizers", "symbols"};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(names); i++)
        printf("%s: %d successful, %d rejected\n", names[i], compared[i][0], compared[i][1]);
    return ff1_check_formats();
}
