/* Independent Clang scalar control for the public FITS signed-16 rule. */
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef bool (*FitsRow)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static double floating(uint64_t bits) { double v; memcpy(&v,&bits,sizeof(v)); return v; }

bool fits_scalar_s16(const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t bits,uint64_t step,uint64_t rgb,
                     uint64_t big,uint64_t missing,uint64_t blank,uint64_t repl,uint64_t low_bits,uint64_t factor_bits)
{
    if (bits!=16 || step!=2 || rgb || n%2 || n>m) return false;
    const double low=floating(low_bits), factor=floating(factor_bits);
    for (size_t i=0;i<n;i+=2) {
        const int16_t sample=(int16_t)((unsigned)src[i]*256u+src[i+1]);
        const uint16_t pixel=missing && (int64_t)sample==(int64_t)blank ? (uint16_t)repl :
                            (uint16_t)lrint(((sample-low)*65535.0)*factor);
        dst[i]=big ? pixel>>8 : pixel;
        dst[i+1]=big ? pixel : pixel>>8;
    }
    return true;
}

#ifdef FITS_INTERPOSE
extern bool __real_vive_fits_decode_row(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                                        uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool __wrap_vive_fits_decode_row(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t bits,uint64_t step,uint64_t rgb,
                                 uint64_t big,uint64_t missing,uint64_t blank,uint64_t repl,uint64_t low,uint64_t factor)
{
    if (bits==16 && !rgb)
        return fits_scalar_s16(s,n,d,m,bits,step,rgb,big,missing,blank,repl,low,factor);
    return __real_vive_fits_decode_row(s,n,d,m,bits,step,rgb,big,missing,blank,repl,low,factor);
}
#endif
