#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(B*,size_t,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);std::string shape(s.shape);auto back=std::stoul(shape),count=std::stoul(shape.substr(shape.find('x')+1));
    std::array<std::vector<B>,8> rows;
    for(size_t k=0;k<rows.size();++k){auto &row=rows[k];row.assign(back+count+2,0xa5);
        for(size_t i=0;i<back;++i)row[1+i]=static_cast<B>(i*37+k*13+19);
        auto expected=row;for(size_t i=0;i<count;++i)expected[1+back+i]=row[1+i%back];
        W out=123;require(!fn(row.data()+1,back+count-1,back,count,&out)&&out==123&&std::all_of(row.begin()+1+back,row.end(),[](B x){return x==0xa5;}),"short backptr modified output");
        require(fn(row.data()+1,back+count,back,count,&out)&&out==count&&row==expected,"backptr pattern/guard differs");
    }
    return measure(s,[&](W i){auto &row=rows[(s.seed+i)%rows.size()];W out;require(fn(row.data()+1,back+count,back,count,&out),"backptr refused");return out+row[1+back+i%count];});}
