#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern bool vive_masked(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);
extern bool vive_checked(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
extern bool vive_affine(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t);

int main(void) {
    static uint8_t a[65536],b[65536],out[65536];
    const uint64_t keys[]={0,1,255,256,UINT64_MAX,UINT64_C(0xa03423ff59c4f9a7)};
    unsigned checked=0, partial=0, projected=0;
    for(unsigned round=0;round<2;round++) {
        for(unsigned k=0;k<65536;k++) {
            unsigned v=k^round;
            a[k]=v>>8;b[k]=(uint8_t)v;
        }
        for(unsigned k=0;k<sizeof(keys)/sizeof(*keys);k++) {
            assert(vive_masked(a,65536,b,65536,out,65536,65536,keys[k]));
            for(unsigned i=0;i<65536;i++) assert(out[i]==(uint8_t)((a[i]*b[i])^keys[k]));
            projected+=65536;
        }
    }
    for(unsigned x=0;x<256;x++)for(unsigned y=0;y<256;y++)for(unsigned parity=0;parity<2;parity++) {
        unsigned lane=(((x*19u+y*7u)&31u)*2u)+parity;
        memset(a,2,64);memset(b,3,64);memset(out,173,64);
        a[lane]=(uint8_t)x;b[lane]=(uint8_t)y;
        bool ok=x*y<=255;
        assert(vive_checked(a,64,b,64,out,64,64)==ok);
        for(unsigned i=0;i<64;i++)
            assert(out[i]==(!ok&&i>=lane?173:i==lane?(uint8_t)(x*y):6));
        checked++;partial+=!ok&&lane!=0;
    }
    for(unsigned i=0;i<80;i++)a[i]=(uint8_t)(i*13+15);
    for(unsigned k=0;k<sizeof(keys)/sizeof(*keys);k++)for(unsigned n=0;n<72;n++)
        for(unsigned missing=0;missing<3;missing++) {
            unsigned sn=missing==1&&n?n-1:n,dn=missing==2&&n?n-1:n;
            memset(out,173,80);
            bool ok=n<=sn&&n<=dn;unsigned written=sn<dn?sn:dn;
            assert(vive_affine(a,sn,out,dn,n,keys[k],UINT64_MAX)==ok);
            for(unsigned i=0;i<80;i++)assert(out[i]==(i<written?(uint8_t)((a[i]*keys[k])^UINT64_MAX):173));
        }
    printf("checked=%u partial=%u projected=%u affine=%u\n",checked,partial,projected,6u*72u*3u);
}
