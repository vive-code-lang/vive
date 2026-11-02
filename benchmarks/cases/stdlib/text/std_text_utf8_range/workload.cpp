#include "fixture.hpp"
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool(*)(const Byte*,std::size_t,const Byte*,std::size_t,Byte*,std::size_t,
                         Word,Word,Word,Word,Word,Word,Word*);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    auto shape=text_shape(settings.shape);
    auto n=shape.bytes/10,half=n/2,third=std::max<std::size_t>(n/3,1);
    struct Edit { std::string_view name; std::size_t lo,hi,width; bool insert; };
    const Edit edits[]{
        {"insert-front",0,0,1,true},{"insert-middle",half,half,2,true},{"insert-end",n,n,half,true},
        {"equal-middle",third,third+third,third,false},{"shrink-middle",third,third+third,1,false},
        {"grow-middle",third,third+1,half+1,false},{"grow-past-tail",n-2,n-1,half+1,false},
        {"erase-middle",third,third+third,0,false}};
    auto selected=std::find_if(std::begin(edits),std::end(edits),[&](const Edit &e){return e.name==shape.action;});
    require(selected!=std::end(edits),"unknown UTF-8 range edit");
    auto lo=10*selected->lo,hi=10*selected->hi,width=10*selected->width;
    auto spare=shape.input=="spare"?shape.bytes+20:0;
    auto raw=repeated("A¢中🙂",n), donor="X"+repeated("π😃xyAB",n)+"Y";
    auto part=donor.substr(1,width);
    auto expected=raw.substr(0,lo)+part+raw.substr(hi);
    auto used=40+expected.size()+donor.size()+width;
    std::vector<Byte> frame(used+1,165);
    auto call=[&](Word mode) {
        Word tag=0;
        require(kernel(reinterpret_cast<const Byte *>(raw.data()),raw.size(),reinterpret_cast<const Byte *>(donor.data()),
                       donor.size(),frame.data(),frame.size(),spare,lo,hi,1,1+width,mode,&tag),"UTF-8 range edit refused");
        return tag;
    };
    auto operation=[&] { require(call(selected->insert)==0,"range edit outcome");return read_word(frame.data(),1); };
    return marked_text(settings,operation,call,[&](Word result){
        check_destination(frame,40,expected,raw.size(),spare);
        require(result==expected.size() && read_word(frame.data(),3)==donor.size() && read_word(frame.data(),4)==width,"range edit lengths");
        auto source=frame.data()+40+expected.size();
        require(std::memcmp(source,donor.data(),donor.size())==0 && std::memcmp(source+donor.size(),part.data(),width)==0
                && frame[used]==165,"range edit lost donor, view or frame boundary");
    });
}
