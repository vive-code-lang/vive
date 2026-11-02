#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_webp(const Byte *src,std::size_t n,Word pos,
        Word *kind,Word *size,Word *data,Word *next) {
    if (!admit(read(src,n),out(kind),out(size),out(data),out(next)) || pos>n || n-pos<8) return false;
    const Byte *p=src+pos;
    Word tag=Word(p[0])<<24 | Word(p[1])<<16 | Word(p[2])<<8 | p[3];
    Word length=Word(p[7])<<24 | Word(p[6])<<16 | Word(p[5])<<8 | p[4];
    const Word at=pos+8,padded=length+(length&1);
    if (padded>n-at || ((length&1) && src[at+length])) return false;
    *kind=tag; *size=length; *data=at; *next=at+padded; return true;
}
