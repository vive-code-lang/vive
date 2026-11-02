#include "mutation.hpp"
#include <cstring>
struct Row { Word key, serial; };
extern "C" bool vive_wide(const std::uint8_t *input, std::size_t, std::uint8_t *output, std::size_t,
                          Word n, Word cut, Word fail, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut,result);
    const auto *keys = reinterpret_cast<const Word *>(input);
    std::vector<Row> rows;
    rows.reserve(n);
    for (Word i=0; i<n; ++i) rows.push_back({keys[i],i});
    rotation_meter(1);
    bool ok = cut<=n;
    if (ok) {
        auto child=std::span(rows).subspan(cut);
        if (child.size()>=2) {
            std::vector<std::pair<Word,std::size_t>> order;
            order.reserve(child.size());
            for (std::size_t i=0; i<child.size(); ++i) {
                if (child[i].serial==fail) { ok=false; break; }
                order.emplace_back(child[i].key,i);
            }
            if (ok) {
                std::sort(order.begin(),order.end());
                for (std::size_t i=0; i<child.size(); ++i) {
                    std::size_t at=i;
                    while (order[at].second != i) {
                        auto next=order[at].second;
                        std::swap(child[at],child[next]);
                        order[at].second=at;
                        at=next;
                    }
                    order[at].second=at;
                }
            }
        }
    }
    rotation_meter(0);
    std::memcpy(output, rows.data(), rows.size()*sizeof(Row));
    *result=ok;
    return true;
}
