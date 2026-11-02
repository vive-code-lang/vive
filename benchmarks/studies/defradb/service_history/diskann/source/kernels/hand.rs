use std::arch::x86_64::*;
use std::ptr::{read_unaligned, write_unaligned};

#[inline(always)]
unsafe fn word(p: *const u8, i: usize) -> f32 { read_unaligned(p.add(4*i).cast()) }
#[inline(always)]
unsafe fn column(sum: __m256d, q: f32, m: __m128) -> __m256d {
    let d=_mm256_sub_pd(_mm256_set1_pd(q.into()),_mm256_cvtps_pd(m));
    _mm256_add_pd(sum,_mm256_mul_pd(d,d))
}
#[no_mangle]
#[target_feature(enable="avx2")]
pub unsafe extern "C" fn manual_rows(q: *const u8,m: *const u8,out: *mut u8,width: usize,rows: usize) -> usize {
    let mut r=0;
    while rows-r>=4 {
        let mut sum=_mm256_setzero_pd();
        let mut c=0;
        while width-c>=4 {
            let load=|i:usize| read_unaligned(m.add(4*((r+i)*width+c)).cast::<__m128>());
            let (a,b,d,e)=(load(0),load(1),load(2),load(3));
            let (ab0,ab1)=(_mm_unpacklo_ps(a,b),_mm_unpackhi_ps(a,b));
            let (de0,de1)=(_mm_unpacklo_ps(d,e),_mm_unpackhi_ps(d,e));
            let fields=[_mm_movelh_ps(ab0,de0),_mm_movehl_ps(de0,ab0),_mm_movelh_ps(ab1,de1),_mm_movehl_ps(de1,ab1)];
            for (i,x) in fields.into_iter().enumerate() { sum=column(sum,word(q,c+i),x); }
            c+=4;
        }
        while c<width {
            let x=|l:usize| word(m,(r+l)*width+c);
            sum=column(sum,word(q,c),_mm_setr_ps(x(0),x(1),x(2),x(3)));
            c+=1;
        }
        let result=_mm256_cvtpd_ps(sum);
        let mag=_mm_and_si128(_mm_castps_si128(result),_mm_set1_epi32(0x7fffffff));
        if _mm_movemask_epi8(_mm_cmpgt_epi32(mag,_mm_set1_epi32(0x7f800000)))!=0 { break; }
        write_unaligned(out.add(4*r).cast::<__m128>(),result);
        r+=4;
    }
    r
}
