/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

/* Exercise the map API used by portable and architecture-specific codelets.
   Each record contains the returned map direction and all caller-visible words. */
static void record(AVTXContext *s, int status, int count)
{
    int header[] = { status, s->map_dir, count };
    if (fwrite(header, sizeof(header), 1, stdout) != 1) exit(2);
    if (status >= 0 && fwrite(s->map, sizeof(*s->map), count, stdout) != (size_t)count) exit(2);
    av_freep(&s->map);
}

int main(void)
{
    int sizes[] = { 2, 3, 4, 5, 7, 8, 9, 15, 16, 25, 27, 32 };
    for (int inv = 0; inv <= 1; inv++)
        for (int kind = -1; kind < 3; kind++) {
            FFTXCodeletOptions option = { .map_dir = kind };
            FFTXCodeletOptions *opts = kind < 0 ? NULL : &option;
            AVTXContext s = { .inv = inv };
            for (unsigned i = 0; i < sizeof(sizes)/sizeof(*sizes); i++)
                for (unsigned j = 0; j < sizeof(sizes)/sizeof(*sizes); j++) {
                    int n = sizes[i], m = sizes[j]; s.len = n*m*2;
                    int r = ff_tx_gen_compound_mapping(&s, opts, inv, n, m);
                    record(&s, r, 2*n*m);
                    if (r >= 0) record(&s, ff_tx_gen_pfa_input_map(&s, opts, n, m), s.len);
                }
            for (int n = 2; n <= 4096; n <<= 1) {
                s.len = n;
                record(&s, ff_tx_gen_ptwo_revtab(&s, opts), n);
                record(&s, ff_tx_gen_default_map(&s, opts), n);
                for (int basis = 4; basis <= 64; basis <<= 1)
                    for (int stride = 0; stride <= basis/2; stride = stride ? stride*2 : 1)
                        record(&s, ff_tx_gen_split_radix_parity_revtab(&s, n, inv, opts, basis, stride), n);
            }
        }
    for (int len = 2; len <= 257; len += 3) {
        AVTXContext child = { .map = av_malloc(sizeof(int)*len) };
        AVTXContext parent = { .len = len, .sub = &child };
        uint32_t random = len;
        for (int i=0;i<len;i++) child.map[i]=i;
        for (int i = len-1; i > 1; i--) {
            random = 1664525u*random + 1013904223u;
            int j = 1 + random % i, tmp = child.map[i];
            child.map[i] = child.map[j]; child.map[j] = tmp;
        }
        record(&parent, ff_tx_gen_inplace_map(&parent, len),len);
        av_free(child.map);
    }
    AVTXContext s = { .len = 32 };
    av_max_alloc(1);
    record(&s, ff_tx_gen_pfa_input_map(&s,NULL,4,2),0);
    record(&s, ff_tx_gen_compound_mapping(&s,NULL,0,8,7),0);
    record(&s, ff_tx_gen_compound_mapping(&s,NULL,0,6,4),0);
    record(&s, ff_tx_gen_ptwo_revtab(&s,NULL),0);
    record(&s, ff_tx_gen_inplace_map(&s,32),0);
    record(&s, ff_tx_gen_split_radix_parity_revtab(&s,32,0,NULL,8,4),0);
    av_max_alloc(SIZE_MAX);
    return 0;
}
