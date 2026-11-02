#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_fixed(Word count,Word align,Word frames,Word size,Word front,Word tail,Word *packets,Word *bytes,Word *duration) {
    if(!admit(out(packets),out(bytes),out(duration)) || !align || !frames || (!count && size>INT64_MAX)) return false;
    const Word n=count ? count : size/align, trim=front+tail;
    if(n>Word(INT64_MAX)/align || n>Word(INT64_MAX)/frames || trim>n*frames)return false;
    *packets=n;*bytes=n*align;*duration=n*frames-trim;return true;
}
