#include "fixture.hpp"
#include <fstream>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool(*)(Word,Word,Word,Word*);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    auto shape=text_shape(settings.shape);
    constexpr std::array<std::string_view,3> modes{"strict","lossy","encode"};
    constexpr std::array<std::string_view,4> kinds{"ascii","bmp","surrogates","unpaired-tail"};
    auto mode=text_index(shape.action,modes),kind=text_index(shape.input,kinds);
    std::ifstream oracle("oracle.tsv");
    Word n,source_shape,source_mode,wanted=0;
    bool found=false;
    while (oracle >> n >> source_shape >> source_mode >> wanted) {
        if (n==shape.bytes && source_shape==kind && source_mode==mode) { found=true;break; }
    }
    require(found,"missing UTF-16 digest oracle");
    auto call=[&](Word action) {
        Word out=0;
        require(kernel(shape.bytes,kind,action,&out),"UTF-16 buyer refused");
        return out;
    };
    return marked_text(settings,[&]{return call(mode);},call,[&](Word value){require(value==wanted,"wrong UTF-16 result");});
}
