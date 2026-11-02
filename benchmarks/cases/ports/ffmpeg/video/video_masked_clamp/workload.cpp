// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "workload.hpp"
using rows::Byte;
using rows::Word;
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool (*)(const Byte*,std::size_t,const Byte*,std::size_t,const Byte*,std::size_t,
                          Byte*,std::size_t,Word,Word,Word);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    return rows::exercise(settings, [&](const rows::Row &r,Byte *out) {
        return kernel(r.plane(0),r.lengths[0],r.plane(1),r.lengths[1],r.plane(2),r.lengths[2],
                      out,r.bytes,r.shape.width,r.shape.big,r.shape.limits);
    }, [](const rows::Shape &s,const std::array<Word,3> &v) {
        auto lower = std::int64_t(v[1])-std::int64_t(s.limits>>16);
        auto value = std::max(std::int64_t(v[0]),lower);
        return std::min(Word(value),v[2]+(s.limits & 65535));
    });
}
