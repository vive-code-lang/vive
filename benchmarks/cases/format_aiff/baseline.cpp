#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_aiff(Word extent,Word offset,Word align,Word *bytes,Word *pts,Word *duration) {
    if (!admit(out(bytes),out(pts),out(duration)) || !align || align>4096 || offset>=extent ||
        offset%align || (extent-offset)%align) return false;
    const Word frames=(extent-offset)/align, limit=4096/align;
    const Word count=frames<limit ? frames : limit;
    *bytes=count*align; *pts=offset/align; *duration=count; return true;
}
