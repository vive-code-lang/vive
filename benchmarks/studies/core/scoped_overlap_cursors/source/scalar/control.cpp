#include <cstdint>
#include <cstddef>
#include <span>

struct View { std::uint8_t *data; std::size_t len; };
extern "C" bool control_worker(const View *v, const std::uint64_t *first, const std::uint64_t *stop,
    const std::uint64_t *dest, const std::uint64_t *side, std::uint64_t *read,
    std::uint64_t *written, std::uint64_t *out, std::uint64_t *status) {
    std::span<std::uint8_t> buf{v->data, v->len};
    auto i=*first, j=*dest;
    const auto limit=*stop;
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
