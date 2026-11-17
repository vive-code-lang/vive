/* Call both implementations with real FFmpeg bit readers and inspect their complete fragment state. */
#include <stdio.h>
#include <stdlib.h>
#include "config.h"
#include "config_components.h"
#undef CONFIG_VP4_DECODER
#define CONFIG_VP4_DECODER 1
#define ff_vp3_decoder token_oracle_vp3
#define ff_vp4_decoder token_oracle_vp4
#define ff_theora_decoder token_oracle_theora
#include VP3_ORIGINAL_SOURCE
#define unpack_dct_coeffs candidate_vp3
#define vp4_unpack_dct_coeffs candidate_vp4
#define VIVE_VP3_TOKEN_READER
#include "vp3_tokens_adapter.h"
#undef unpack_dct_coeffs
#undef vp4_unpack_dct_coeffs

typedef struct {
    Vp3DecodeContext s;
    AVCodecContext av;
    Vp3Fragment fragments[96];
    int16_t tokens[96 * 64];
    int lists[3][96];
    VP4Predictor row[8];
} Picture;

static uint32_t seed = 0x43a7ba29;
static uint32_t draw(void) { seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5; }
static VLCElem books[4][2048];
static CoeffVLCs vlcs;

/* VP3's unconstrained random corpus omits overlong zero runs; all 32 symbols
 * are exercised independently in the explicit first-token sweep and in VP4. */
static void codebooks(int mode)
{
    static const uint8_t no_run[] = {0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22};
    for (int t = 0; t < 4; t++) {
        for (int i = 0; i < 2048; i++) {
            int v = (i >> 6) + (mode == 2 ? 0 : 7 * t);
            books[t][i].sym = mode == 0 ? no_run[v % sizeof(no_run)] : v & 31;
            books[t][i].len = 5;
        }
    }
    for (int i = 0; i < 80; i++) vlcs.vlc_tabs[i] = books[i % 4];
}

static void setup(Picture *p, int trial, int one)
{
    memset(p, 0, sizeof(*p));
    Vp3DecodeContext *s = &p->s;
    s->avctx = &p->av;
    p->av.flags = trial & 2 ? AV_CODEC_FLAG_GRAY : 0;
    int w = one ? 1 : 1 + draw()%8, h = one ? 1 : 1 + draw()%6;
    s->y_superblock_width = (w+3)/4;
    s->fragment_width[0] = w; s->fragment_height[0] = h;
    s->fragment_width[1] = (w+1)/2; s->fragment_height[1] = (h+1)/2;
    s->all_fragments = p->fragments; s->dct_tokens_base = p->tokens; s->dc_pred_row = p->row;
    s->coeff_vlc = &vlcs;
    for (int plane = 0; plane < 3; plane++) {
        int area = s->fragment_width[!!plane] * s->fragment_height[!!plane], coded = 0;
        int start = s->fragment_start[plane] = s->fragment_count;
        s->fragment_count += area;
        s->coded_fragment_list[plane] = p->lists[plane];
        for (int i = 0; i < area; i++) {
            int frag = start + i;
            p->fragments[frag].coding_method = one ? MODE_INTRA : draw()%9;
            p->fragments[frag].dc = draw();
            if (p->fragments[frag].coding_method != MODE_COPY) p->lists[plane][coded++] = frag;
        }
        for (int i = 0; i < 64; i++) {
            s->num_coded_frags[plane][i] = coded;
            s->dct_tokens[plane][i] = p->tokens;
        }
    }
    memset(p->tokens, 0xb7, sizeof(p->tokens));
    memset(p->row, 0xa9, sizeof(p->row));
}

static void put(uint8_t *wire, unsigned *pos, int n, unsigned value)
{
    for (int bit = n-1; bit >= 0; bit--, (*pos)++)
        wire[*pos/8] |= ((value >> bit) & 1) << (7-(*pos & 7));
}

static void compare(const Picture *a, const Picture *b, int trial)
{
    const char *part = NULL;
#define MATCH(field) if (memcmp(&a->field, &b->field, sizeof(a->field))) part = #field
    MATCH(fragments); MATCH(tokens); MATCH(row); MATCH(s.num_coded_frags);
    for (int p = 0; p < 3; p++)
        for (int i = 0; i < 64; i++)
            if (a->s.dct_tokens[p][i] - a->tokens != b->s.dct_tokens[p][i] - b->tokens)
                part = "token cursor";
    if (part) { fprintf(stderr, "trial %d: %s differs\n", trial, part); exit(1); }
#undef MATCH
}

/* A run at the last coefficient has no successor level. The old C decoder
 * decrements num_coded_frags[plane][64], which can corrupt the next plane. */
static void terminal_runs(Picture *p)
{
    codebooks(2);
    for (int plane = 0; plane < 3; plane++) {
        setup(p, 0, 1);
        for (int i = 0; i < 3; i++)
            if (i != plane) memset(p->s.num_coded_frags[i], 0, sizeof(p->s.num_coded_frags[i]));
        p->s.total_num_coded_frags = 1;
        uint8_t wire[128 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        unsigned bits = 8; /* two DC table indexes */
        put(wire, &bits, 5, 9);
        put(wire, &bits, 8, 0); /* two AC table indexes */
        for (int i = 1; i < 63; i++) put(wire, &bits, 5, 9);
        put(wire, &bits, 5, 7); put(wire, &bits, 3, 1);
        GetBitContext gb;
        init_get_bits(&gb, wire, bits);
        if (candidate_vp3(&p->s, &gb) != 0 || get_bits_count(&gb) != bits ||
            *p->s.dct_tokens[plane][63] != 5 || p->s.total_num_coded_frags != 1)
            exit(1);
        for (int i = 0; i < 3; i++)
            for (int k = 0; k < 64; k++)
                if (p->s.num_coded_frags[i][k] != (i == plane)) exit(1);
    }
}

int main(void)
{
    Picture *a = malloc(sizeof(*a)), *b = malloc(sizeof(*b));
    int accepted[2] = {0}, refused[2] = {0};
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 1536; i++) {
        int vp4 = i & 1, explicit_token = i < 512;
        uint8_t wire[512 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        unsigned bits;
        codebooks(explicit_token ? 2 : vp4);
        unsigned saved = seed;
        setup(a, i, explicit_token); seed = saved; setup(b, i, explicit_token);
        if (explicit_token) {
            unsigned token = (i/2)%32;
            bits = vp4 ? 16 : 8;
            put(wire, &bits, 5, token);
            if (token < 7) put(wire, &bits, eob_run_table[token].bits, draw());
            else {
                put(wire, &bits, coeff_get_bits[token], draw());
                put(wire, &bits, zero_run_get_bits[token], draw());
            }
            put(wire, &bits, 5, 6); put(wire, &bits, 12, 4095);
            bits += 512; /* zero symbols terminate all remaining levels */
        } else {
            bits = !(i % 19) ? draw()%17 : 1 + draw()%4000;
            for (unsigned j = 0; j < (bits + 7)/8; j++) wire[j] = draw();
        }
        GetBitContext ga, gb;
        init_get_bits(&ga, wire, bits); init_get_bits(&gb, wire, bits);
        int orig = vp4 ? vp4_unpack_dct_coeffs(&a->s, &ga) : unpack_dct_coeffs(&a->s, &ga);
        int edit = vp4 ? candidate_vp4(&b->s, &gb) : candidate_vp3(&b->s, &gb);
        if (orig != edit || get_bits_count(&ga) != get_bits_count(&gb)) {
            fprintf(stderr, "trial %d: return %d/%d at bit %d/%d\n", i, orig, edit,
                    get_bits_count(&ga), get_bits_count(&gb)); return 1;
        }
        compare(a, b, i);
        (orig < 0 ? refused : accepted)[vp4]++;
    }
    printf("VP3/Theora accepted %d refused %d; VP4 accepted %d refused %d; 32 explicit symbols\n",
           accepted[0], refused[0], accepted[1], refused[1]);
    terminal_runs(a);
    puts("terminal zero runs preserved all 64 counters in each of the three planes");
    free(a); free(b);
    return 0;
}
