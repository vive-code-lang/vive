/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VVC_LINE(name,size,mat)                                          \
void ff_vvc_inv_##name##_##size(int *c,ptrdiff_t stride,size_t nz)        \
{ ff_vive_vvc_line(c,stride,nz,size,mat); }
#define VVC_LINES(n) VVC_LINE(dct2,n,NULL)                               \
    VVC_LINE(dct8,n,&ff_vvc_dct8_##n##x##n[0][0])                        \
    VVC_LINE(dst7,n,&ff_vvc_dst7_##n##x##n[0][0])
VVC_LINE(dct2,2,NULL)
VVC_LINES(4)
VVC_LINES(8)
VVC_LINES(16)
VVC_LINES(32)
VVC_LINE(dct2,64,NULL)
#undef VVC_LINES
#undef VVC_LINE
void ff_vvc_inv_lfnst_1d(int *v,const int *u,int nz,int size,int mode,int idx,int bits)
{ ff_vive_vvc_lfnst(v,u,nz,size,mode,idx,bits); }
