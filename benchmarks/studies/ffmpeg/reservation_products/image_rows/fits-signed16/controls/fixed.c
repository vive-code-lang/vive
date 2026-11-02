#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
extern bool vive_fits_s16_fixed(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);
bool vive_fits_decode_row(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t bits,uint64_t step,uint64_t rgb,
                          uint64_t big,uint64_t missing,uint64_t blank,uint64_t repl,uint64_t low,uint64_t factor)
{
    return vive_fits_s16_fixed(s,n,d,m,low,factor);
}
