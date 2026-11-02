#define exercise original_png_exercise
#include "original_workload.cpp"
#undef exercise
namespace bench {
Sample exercise(void *ptr,const Settings &settings) {
    const auto fn=reinterpret_cast<RowFn>(ptr);
    unsigned filter=settings.shape=="none"?0:settings.shape=="sub"?1:3;
    check_rows(fn);check_refusals(fn);
    std::vector<Plane> source(height),raster(height);
    Pixels previous{};
    for(size_t y=0;y<height;++y){auto raw=image_row(y);auto *enc=source[y].bytes.data()+16;
        auto kind=y%5;encode(raw.data(),previous.data(),enc,row_bytes,kind,channels);
        auto &out=raster[y].bytes;out.fill(guard);auto count=untouched;
        require(fn(enc,row_bytes,y?raster[y-1].bytes.data():nullptr,y?row_bytes:0,out.data(),row_bytes,kind,channels,&count)
                && count==row_bytes && std::equal(raw.begin(),raw.end(),out.begin())
                && std::all_of(out.begin()+row_bytes,out.end(),[](Byte b){return b==guard;}),"packed PNG filter differs");
        previous=raw;
    }
    size_t y=filter+5*(settings.seed%((height-1-filter)/5+1));
    return measure(settings,[&](std::uint64_t i){auto &out=raster[y].bytes;std::uint64_t n;
        require(fn(source[y].bytes.data()+16,row_bytes,y?raster[y-1].bytes.data():nullptr,y?row_bytes:0,
                   out.data(),row_bytes,filter,channels,&n),"PNG filter refused");
        y+=5;if(y>=height)y=filter;return n+out[i%row_bytes];});
}
}
