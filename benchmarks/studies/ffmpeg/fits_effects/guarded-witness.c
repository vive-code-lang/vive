#pragma STDC FENV_ACCESS ON
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
typedef bool row(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);
extern row vive_fits_s16_fixed, vive_fits_s16_flat, vive_fits_s16_record, vive_fits_s16_eager, vive_fits_s16_guarded;
static row *const functions[]={vive_fits_s16_fixed,vive_fits_s16_flat,vive_fits_s16_record,vive_fits_s16_guarded};
static uint64_t bits(double d){uint64_t x;memcpy(&x,&d,sizeof x);return x;}
static unsigned draw(row *fn,const uint8_t *src,uint8_t *dst,uint64_t low,uint64_t inv){
    feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
    for(unsigned y=0;y<512;y++)assert(fn(src+y*1024,1024,dst+y*1024,1024,low,inv));
    return fetestexcept(FE_ALL_EXCEPT);
}
static int partial(row *fn,const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t low,uint64_t inv,int *flags){
    memset(dst,0xa5,12);feclearexcept(FE_ALL_EXCEPT);
    int ok=fn(src,n,dst,m,low,inv);*flags=fetestexcept(FE_ALL_EXCEPT);
    return ok;
}
int main(int argc,char **argv) {
    setvbuf(stdout,NULL,_IOLBF,0);
    assert(argc==2);
    FILE *f=fopen(argv[1],"rb");assert(f);
    size_t bytes=512*1024;uint8_t *src=malloc(bytes),*stock=malloc(bytes),*out=malloc(bytes);
    assert(src&&stock&&out&&fread(src,1,bytes,f)==bytes);fclose(f);
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    const uint64_t lows[]={0,0x8000000000000000ULL,0x7ff8000000000042ULL,0x7ff0000000000042ULL,1,0xfff0000000000000ULL};
    const uint64_t factors[]={0x3ee0000000000000ULL,0xbfe0000000000000ULL,0,0x7ff0000000000000ULL};
    const uint8_t pixels[10]={0,1,0,3,0x80,0,0x7f,0xff,0,9};
    const size_t lengths[][2]={{0,0},{0,1},{1,0},{2,0},{2,1},{2,2},{3,2},{4,2},{4,3},{4,4},{8,7},{8,8},{9,10}};
    unsigned comparisons=0;
    for(unsigned mode=0;mode<4;mode++){
        assert(fesetround(modes[mode])==0);
        double scale=strtod("1.4282676717429E-2",NULL),zero=strtod("4.6800000000000E2",NULL);
        double low=(0.0-zero)/scale, high=(936.0-zero)/scale, inv=1.0/(high-low);
        unsigned baseline=draw(functions[0],src,stock,bits(low),bits(inv));
        for(unsigned arm=1;arm<4;arm++){
            unsigned flags=draw(functions[arm],src,out,bits(low),bits(inv));
            assert(flags==baseline && memcmp(stock,out,bytes)==0);
        }
        for(unsigned l=0;l<6;l++)for(unsigned z=0;z<4;z++)for(unsigned k=0;k<sizeof lengths/sizeof *lengths;k++){
            int ref_flags;uint8_t expected[12],actual[12];size_t n=lengths[k][0],m=lengths[k][1];
            int ok=partial(functions[0],pixels,n,expected,m,lows[l],factors[z],&ref_flags);
            for(unsigned arm=1;arm<4;arm++){
                int flags;int matched=partial(functions[arm],pixels,n,actual,m,lows[l],factors[z],&flags);
                assert(ok==matched && flags==ref_flags && memcmp(actual,expected,12)==0);
                comparisons++;
            }
        }
        printf("mode %d input_pixels 262144 status ok reference_flags %u\n",modes[mode],baseline);
    }
    assert(fesetround(FE_TONEAREST)==0);
    for(unsigned prefix=0;prefix<=2;prefix+=2){
        uint8_t expected[12],early[12];int fixed_flags,early_flags;
        int fixed=partial(functions[0],pixels,4,expected,prefix,0,factors[0],&fixed_flags);
        int eager=partial(vive_fits_s16_eager,pixels,4,early,prefix,0,factors[0],&early_flags);
        printf("status fixed=%d eager=%d observed_flags=%x/%x\n",fixed,eager,fixed_flags,early_flags);
        assert(!fixed && !eager && early_flags==0);
        assert((memcmp(expected,early,12)!=0)==(prefix==2));
        printf("short_destination %u fixed_first %02x%02x eager_first %02x%02x flags %x/%x\n",
               prefix,expected[0],expected[1],early[0],early[1],fixed_flags,early_flags);
    }
    printf("guarded_refusal_and_fp_comparisons %u\n",comparisons);
    free(out);free(stock);free(src);
}
