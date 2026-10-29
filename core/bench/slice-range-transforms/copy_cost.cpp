#include <algorithm>
#include <bit>
#include <cstdint>
#include <vector>

extern "C" bool copy_clock_start(uint64_t),copy_clock_stop(uint64_t);
template<class T,class B> void one(const uint64_t *raw,uint64_t *out,size_t n,size_t m,size_t first,size_t count) {
    std::vector<T> dest(n),source(m);
    for(size_t i=0;i<n;++i) dest[i]=std::bit_cast<T>(static_cast<B>(raw[i]));
    for(size_t i=0;i<m;++i) source[i]=std::bit_cast<T>(static_cast<B>(raw[n+i]));
    copy_clock_start(first);
    std::copy(source.begin()+1,source.begin()+1+count,dest.begin()+first);
    copy_clock_stop(first);
    for(size_t i=0;i<n;++i) out[i]=std::bit_cast<B>(dest[i]);
    for(size_t i=0;i<m;++i) out[n+i]=std::bit_cast<B>(source[i]);
}
extern "C" void stock_copy_worker(uint64_t kind,const uint64_t *raw,uint64_t *out,size_t n,size_t m,size_t first,size_t count) {
    if(kind==0) one<uint64_t,uint64_t>(raw,out,n,m,first,count);
    else if(kind==1) one<float,uint32_t>(raw,out,n,m,first,count);
    else one<double,uint64_t>(raw,out,n,m,first,count);
}
