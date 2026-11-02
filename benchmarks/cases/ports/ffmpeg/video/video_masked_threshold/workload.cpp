// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "workload.hpp"
using rows::Byte;
using rows::Word;
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool (*)(const Byte*,std::size_t,const Byte*,std::size_t,Byte*,std::size_t,
                          Word,Word,Word,Word);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    return rows::exercise(settings, [&](const rows::Row &r,Byte *out) {
        return kernel(r.plane(0),r.lengths[0],r.plane(1),r.lengths[1],out,r.bytes,
                      r.shape.width,r.shape.big,r.shape.difference,r.shape.cutoff);
    }, [](const rows::Shape &s,const std::array<Word,3> &v) {
        if (s.difference) {
            auto reduced = std::int64_t(v[1])-std::int64_t(s.cutoff);
            return std::min(v[0],Word(std::max(std::int64_t(0),reduced)));
        }
        auto difference=std::int64_t(v[0])-std::int64_t(v[1]);
        return (difference>std::int64_t(s.cutoff) || difference < -std::int64_t(s.cutoff)) ? v[1] : v[0];
    });
}
