// SPDX-License-Identifier: LGPL-2.1-or-later
#include <cstdint>
using W=std::uint64_t;
extern "C" bool layout(W channels,W samples,W fmt,W align,W *line,W *size,W *planes) {
    constexpr W widths[]={1,2,4,4,8,1,2,4,4,8,8,8};
    constexpr W limit=INT32_MAX;
    if (fmt>=12 || !channels || channels>limit || !samples || samples>limit || align>limit) return false;
    if (!align) { if (samples>limit-31) return false; samples=(samples+31)&~W(31);align=1; }
    W overhead=channels*align, width=widths[fmt];
    if (overhead>limit || channels*samples>(limit-overhead)/width) return false;
    bool planar=(fmt>=5&&fmt<=9)||fmt==11;
    *line=((planar?samples:samples*channels)*width+align-1)&~(align-1);
    *planes=planar?channels:1;
    *size=*line**planes;
    return true;
}
