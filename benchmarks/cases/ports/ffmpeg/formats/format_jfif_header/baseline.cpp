#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_jfif_header(Byte *dst,std::size_t cap,
    const Byte *dc_y,std::size_t y,const Byte *dc_c,std::size_t c,const Byte *dc,std::size_t d,
    const Byte *ac_y,std::size_t ay,const Byte *ac_y_codes,std::size_t ayc,
    const Byte *ac_c,std::size_t ac,const Byte *ac_c_codes,std::size_t acc) {
    if (!admit(write(dst,cap),read(dc_y,y),read(dc_c,c),read(dc,d),read(ac_y,ay),
               read(ac_y_codes,ayc),read(ac_c,ac),read(ac_c_codes,acc))) return false;
    constexpr Byte header[]={0xff,0xd8,0xff,0xe0,0,0x10,0x4a,0x46,0x49,0x46,0,1,1,0,0,0,0,0,0,0,0xff,0xc4,1,0xa2};
    std::size_t at=0;
    for (unsigned width:{8,8,4,4}) {
        if (width>cap-at) return false;
        std::memcpy(dst+at,header+at,width); at+=width;
    }
    struct Table { Byte id; std::size_t extent; const Byte *counts; std::size_t count; const Byte *codes; std::size_t length; };
    const Table tables[]={{0,29,dc_y,y,dc,d},{1,29,dc_c,c,dc,d},{16,179,ac_y,ay,ac_y_codes,ayc},{17,179,ac_c,ac,ac_c_codes,acc}};
    for (const auto &table:tables) {
        if (table.extent>cap-at) return false;
        dst[at]=table.id;
        if (table.count>16) return false;
        if (table.count) std::memcpy(dst+at+1,table.counts,table.count);
        if (table.length>table.extent-17) return false;
        if (table.length) std::memcpy(dst+at+17,table.codes,table.length);
        at+=table.extent;
    }
    return true;
}
