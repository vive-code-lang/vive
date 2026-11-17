/* SPDX-License-Identifier: LGPL-2.1-or-later */
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/rka.c"
#include "libavutil/intreadwrite.h"
#include "rka_decoder.h"

bool vive_rka_range_bool(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_rka_range_update(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_rka_frequency(uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_rka_adaptive_init(uint8_t *,size_t,uint64_t);
bool vive_rka_adaptive(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_rka_magnitude(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);

static uint32_t seed = 215359;
static uint32_t draw(void) {
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return seed;
}
static void check_cursor(const ACoder *c, const uint8_t *s) {
    assert(AV_RL32(s) == bytestream2_tell(&c->gb));
    assert(AV_RL32(s+4)==c->low && AV_RL32(s+8)==c->high && AV_RL32(s+12)==c->value);
}
static void init(ACoder *c, uint8_t *s, const uint8_t *input, size_t n) {
    bytestream2_init(&c->gb,input,n); init_acoder(c);
    assert(vive_rka_range_start(input,n,s,16));check_cursor(c,s);
}
static void check_tree(const AdaptiveModel *m, const uint8_t *data) {
    assert(AV_RL32(data)==(unsigned)m->last && AV_RL32(data+4)==(unsigned)m->total);
    assert(AV_RL32(data+8)==(unsigned)m->buf_size && AV_RL16(data+12)==(unsigned)m->sum);
    assert(AV_RL16(data+14)==m->aprob0 && AV_RL16(data+16)==m->aprob1);
    for(int j=0;j<2;j++)
        for(int k=0;k<m->buf_size+5;k++)
            assert(AV_RL16(data+20+2*((m->buf_size+5)*j+k))==m->prob[j][k]);
}
int main(void) {
    uint8_t input[8192], state[16], model[1064], magnitude[284];
    ACoder c;
    unsigned count=0, trees=0, symbols=0;
    for(unsigned n=0;n<512;n++) {
        for(unsigned i=0;i<sizeof(input);i++)input[i]=draw();
        init(&c,state,input,n);
        for(unsigned j=0;j<48;j++) {
            unsigned a=1+draw()%4096,b=1+draw()%4096;
            uint64_t out;
            int bit=ac_decode_bool(&c,a,b);
            assert(vive_rka_range_bool(input,n,state,16,a,b,&out));
            assert((int64_t)out==bit);check_cursor(&c,state);count++;
            if(bit<0)break;
            unsigned f=1+draw()%65536, target=0;
            int ok=ac_get_freq(&c,f,&target);
            uint64_t granted;
            assert(vive_rka_frequency(state,16,f,0,&out,&granted));
            assert(granted==(ok==0) && out==target);check_cursor(&c,state);count++;
            if(ok<0)break;
            ok=ac_update(&c,target,1);
            assert(vive_rka_range_update(input,n,state,16,target,1,&out));
            assert(out==(ok==0));check_cursor(&c,state);count++;
            if(ok<0)break;
        }
    }
    for(int n=8;n<=256;n*=2) {
        AdaptiveModel am={0};assert(!adaptive_model_init(&am,n));
        assert(vive_rka_adaptive_init(model,20+4*(n+5),n));check_tree(&am,model);
        for(unsigned i=0;i<sizeof(input);i++)input[i]=draw();
        init(&c,state,input,sizeof(input));
        for(int j=0;j<6200 && bytestream2_get_bytes_left(&c.gb)>128;j++){
            unsigned limit=1+draw()%n, original=0;uint64_t out;
            assert(!amdl_decode_int(&am,&c,&original,limit));
            assert(vive_rka_adaptive(input,sizeof(input),state,16,model,20+4*(n+5),limit,&out));
            assert(out==original);check_cursor(&c,state);check_tree(&am,model);trees++;
        }
        adaptive_model_free(&am);
    }
    for(unsigned bits=0;bits<=16;bits++){
        Model64 m={0};model64_init(&m,bits);
        AV_WL32(magnitude,m.zero[0]);AV_WL32(magnitude+4,m.zero[1]);
        AV_WL32(magnitude+8,m.sign[0]);AV_WL32(magnitude+12,m.sign[1]);
        AV_WL32(magnitude+16,m.size);AV_WL32(magnitude+20,m.bits);
        for(unsigned i=0;i<65;i++){AV_WL16(magnitude+24+i*2,m.val4[i]);AV_WL16(magnitude+154+i*2,m.val1[i]);}
        for(unsigned i=0;i<sizeof(input);i++)input[i]=draw();
        init(&c,state,input,sizeof(input));
        for(unsigned j=0;j<4096 && bytestream2_get_bytes_left(&c.gb)>128;j++){
            int32_t v;assert(!mdl64_decode(&c,&m,&v));uint64_t out;
            assert(vive_rka_magnitude(input,sizeof(input),state,16,magnitude,sizeof(magnitude),0,&out));
            assert((uint32_t)v==out);check_cursor(&c,state);
            assert(AV_RL32(magnitude)==m.zero[0] && AV_RL32(magnitude+4)==m.zero[1] &&
                   AV_RL32(magnitude+8)==m.sign[0] && AV_RL32(magnitude+12)==m.sign[1]);
            for(unsigned i=0;i<65;i++)assert(AV_RL16(magnitude+24+i*2)==m.val4[i] &&
                                              AV_RL16(magnitude+154+i*2)==m.val1[i]);
            symbols++;
        }
    }
    printf("%u arithmetic transitions, %u adaptive integer symbols, %u signed errors\n",count,trees,symbols);
    return 0;
}
