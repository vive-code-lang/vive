#include <cstddef>
#include <cstdint>
extern "C" void cpp_xor(const uint8_t *a,const uint8_t *b,uint8_t *d,size_t n) {
    for(size_t i=0;i<n;i++)d[i]=a[i]^b[i];
}
extern "C" bool cpp_sum(const uint8_t *a,const uint8_t *b,uint8_t *d,size_t n,uint64_t reject) {
    for(size_t i=0;i<n;i++){
        unsigned s=unsigned(a[i])+unsigned(b[i]);
        if(a[i]==reject||s>255)return false;
        d[i]=uint8_t(s);
    }
    return true;
}
