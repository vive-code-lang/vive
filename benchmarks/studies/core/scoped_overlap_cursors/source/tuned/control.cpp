#include <cstdint>
#include <cstddef>
#include <span>
#include <algorithm>
#include <cstring>

struct View { std::uint8_t *data; std::size_t len; };
extern "C" bool control_worker(const View *v, const std::uint64_t *first, const std::uint64_t *stop,
    const std::uint64_t *dest, const std::uint64_t *side, std::uint64_t *read,
    std::uint64_t *written, std::uint64_t *out, std::uint64_t *status) {
    std::span<std::uint8_t> buf{v->data, v->len};
    auto i=*first, j=*dest;
    const auto limit=*stop;
    if (*side==0 && i<limit && limit<=buf.size() && j<=buf.size()) {
        const auto n=limit-i;
        if (n>=64 && n<=buf.size()-j && j>i && j-i<n) {
            const auto period=j-i;
            if (period==1) std::fill_n(buf.data()+j,n,buf[i]);
            else {
                std::memcpy(buf.data()+j,buf.data()+i,period);
                for (auto filled=period;filled<n;) {
                    const auto take=std::min(filled,n-filled);
                    std::memcpy(buf.data()+j+filled,buf.data()+j,take);
                    filled+=take;
                }
            }
            *read=limit; *written=j+n; *out=buf[j+n-1]; *status=0;
            return true;
        }
    }
    std::uint64_t last=51, outcome=0;
    bool store_first=*side != 0;
    while (store_first || i < limit) {
        if (!store_first) {
            if (i >= buf.size()) { outcome=1; break; }
            last=buf[i];
        }
        store_first=false;
        if (j >= buf.size()) { outcome=2; break; }
        buf[j]=static_cast<std::uint8_t>(last);
        ++i; ++j;
    }
    *read=i; *written=j; *out=last; *status=outcome;
    return true;
}
