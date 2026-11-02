// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "job.h"
#include <algorithm>
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Decode=bool(*)(const B*,size_t,B*,size_t,W,W,W,W*);
struct Row {std::array<B,768> last;W edge,prior;};
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    auto decode=reinterpret_cast<Decode>(symbol);
    const bool regular=settings.shape=="regular", interrupt=settings.shape=="interrupt";
    require(regular||interrupt||settings.shape=="run","unknown sample row");
    std::array<Row,8> rows;
    std::array<B,776> output;
    constexpr int exponents[]={0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,5,5,6,6,7,7,8,9,10,11,12,13,14,15};
    auto call=[&](const Row &r,SampleJob &job,W &next,size_t cap){
        return decode(r.last.data(),r.last.size(),output.data(),cap,reinterpret_cast<uintptr_t>(&job),r.edge,r.prior,&next);
    };
    for(size_t r=0;r<rows.size();++r){
        auto &row=rows[r];row.prior=3*r;
        for(size_t x=0;x<256;++x)for(int c=0;c<3;++c)row.last[3*x+c]=23*r+7*c+(regular?x*(3+4*c):0);
        row.edge=row.last[0]+256u*row.last[1]+65536u*row.last[2];
        output.fill(0xa5);SampleJob job{0,0,0,0,UINT64_MAX,interrupt};W next=0xfeed;
        require(call(row,job,next,768),"JPEG-LS row refused");
        require(std::equal(row.last.begin(),row.last.end(),output.begin()) &&
                std::all_of(output.begin()+768,output.end(),[](B v){return v==0xa5;}),"JPEG-LS lossless pixels or tail differ");
        W expected=row.prior, symbols=0, context_sum=0;
        if(regular){
            auto quant=[](int d){int magnitude=std::abs(d);int q=(magnitude>0)+(magnitude>=3)+(magnitude>=7)+(magnitude>=21);return d<0?-q:q;};
            for(int x=0;x<256;++x)for(int c=0;c<3;++c){
                int b=row.last[3*x+c],a=row.last[3*std::max(0,x-1)+c],d=row.last[3*std::min(255,x+1)+c];
                context_sum+=std::abs(81*quant(d-b)+9*quant(b-a));
            }
            require(job.regular==768&&job.bits==0&&job.context_sum==context_sum,"regular contexts differ");
        }else if(interrupt){
            for(int x=0;x<256;++x){context_sum+=3*exponents[expected];if(expected)--expected;}
            require(job.interrupted==768&&job.bits==512&&job.context_sum==context_sum,"interrupted-run calls differ");
        }else{
            for(int left=256;left>0;){int step=1<<exponents[expected];++symbols;
                if(step>left)break;left-=step;expected=std::min<W>(31,expected+1);}
            require(job.bits==symbols&&job.regular==0&&job.interrupted==0,"long run calls differ");
        }
        require(next==expected,"JPEG-LS next run index differs");
        output.fill(0xa5);job={0,0,0,0,UINT64_MAX,interrupt};next=0xfeed;
        require(!call(row,job,next,767)&&next==0xfeed&&std::all_of(output.begin(),output.end(),[](B v){return v==0xa5;}),
                "short RGB row wrote output");
        job.limit=0;
        require(!call(row,job,next,768)&&next==0xfeed&&std::all_of(output.begin(),output.end(),[](B v){return v==0xa5;}),
                "empty entropy stream changed output");
    }
    return measure(settings,[&](W i){
        auto &row=rows[(i+settings.seed)%rows.size()];
        SampleJob job{0,0,0,0,UINT64_MAX,interrupt};W next;
        require(call(row,job,next,768),"JPEG-LS row refused");
        return next+job.regular+job.bits+job.interrupted+output[i%768];
    });
}
