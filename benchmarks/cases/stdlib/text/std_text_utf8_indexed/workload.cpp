#include "fixture.hpp"
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool(*)(const Byte*,std::size_t,Byte*,std::size_t,Word,Word,Word,Word,Word,Word,Word*);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    auto shape=text_shape(settings.shape);
    constexpr std::array<std::string_view,3> actions{"insert","remove","erase"};
    Word op=5+text_index(shape.action,actions);
    auto spare=shape.input.find("-spare")!=std::string_view::npos?16:0;
    auto pos=shape.input.substr(0,shape.input.find('-'));
    auto n=shape.bytes/10;
    auto raw=repeated("A¢中🙂",n);
    Word lo=pos=="front"?0:pos=="middle"?10*(n/2)+3:raw.size()-(op==5?0:4);
    Word width=pos=="front"?1:pos=="middle"?3:4;
    Word hi=op==7?lo+width:0, code=pos=="front"?65:0x10ffff;
    Word returned=op==5?code:op==7?0:pos=="front"?65:pos=="middle"?0x4e2d:0x1f642;
    std::string expected=op==5?raw.substr(0,lo)+(pos=="front"?"A":"\xf4\x8f\xbf\xbf")+raw.substr(lo):
                               raw.substr(0,lo)+raw.substr(lo+width);
    std::vector<Byte> frame(32+raw.size()+16,165);
    auto call=[&](Word mode) {
        Word tag=0;
        require(kernel(reinterpret_cast<const Byte *>(raw.data()),raw.size(),frame.data(),frame.size(),
                       spare,raw.size(),mode,code,lo,hi,&tag),"indexed UTF-8 edit refused");
        return tag;
    };
    auto operation=[&] { require(call(op)==0,"indexed edit outcome"); return read_word(frame.data(),3)+read_word(frame.data(),1); };
    return marked_text(settings,operation,call,[&](Word result){
        check_destination(frame,32,expected,raw.size(),spare);
        require(read_word(frame.data(),3)==returned && result==returned+expected.size(),"incorrect removed or inserted scalar");
        require(std::all_of(frame.begin()+32+expected.size(),frame.end(),[](Byte b){return b==165;}),"indexed edit wrote past result");
    });
}
