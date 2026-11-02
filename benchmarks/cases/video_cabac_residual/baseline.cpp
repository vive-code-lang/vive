// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "cabac.hpp"
using namespace video;
extern "C" bool cpp_video_cabac_residual(const byte *src,size_t n,const byte *table,size_t nt,byte *states,size_t ns,
    byte *cursor,size_t nr,const byte *scan,size_t nscan,const byte *factors,size_t nf,byte *coeff,size_t nc,
    byte *order,size_t no,byte *nnz,size_t nz,word field,word wide,word group,word *out){
    if(!admitted(read(src,n),read(table,nt),write(states,ns),write(cursor,nr),read(scan,nscan),read(factors,nf),
                 write(coeff,nc),write(order,no),write(nnz,nz),result(out))||
       field>1||wide>1||group>1||n<4||nt<1280||ns<1024||nr<12||nscan<16||nf<64||no<16||nz<120)return false;
    const unsigned span=32u<<wide,blocks=group?4:1;
    if(nc<span*blocks)return false;
    unsigned count=0;
    for(unsigned i=0;i<blocks;++i){
        cabac::Reader rc{src,n,table,states,cabac::load32(cursor),cabac::load32(cursor+4),cabac::load32(cursor+8)};
        if(rc.range<256||rc.range>510)return false;
        const unsigned cell=12+(i&1)+(i/2)*8;
        const unsigned cbf=93+(nnz[cell-1]!=0)+2*(nnz[cell-8]!=0);
        if(!rc.block(scan,factors,coeff+i*span,order,field,wide,cbf,count))return false;
        cabac::store32(cursor,rc.low);cabac::store32(cursor+4,rc.range);cabac::store32(cursor+8,rc.pos);
        nnz[cell]=count;
    }
    *out=group?4:count;
    return true;
}
