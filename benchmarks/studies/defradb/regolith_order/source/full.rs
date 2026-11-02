#[cfg(test)]
mod vive_original_comparison_replay {
    use super::compare_internal_split;
    type Pair<'a> = (&'a [u8], &'a [u8], &'a [u8], u8);

    #[inline(always)]
    fn compare_all(pairs: &[Pair<'_>], outputs: &mut [u8]) {
        for (out,(a,b,t,_)) in outputs.iter_mut().zip(pairs) {
            *out=(compare_internal_split(a,b,t) as i8+1) as u8;
        }
    }

    #[inline(never)]
    fn measured_original_pairs(pairs: &[Pair<'_>], outputs: &mut [u8]) {
        compare_all(pairs,outputs);
    }

    #[test]
    fn full_original_pairs() {
        let tape=std::fs::read(std::env::var_os("REGOLITH_FULL_KEY_TAPE").unwrap()).unwrap();
        let mut pairs=Vec::new();
        let mut rest=tape.as_slice();
        while !rest.is_empty() {
            let (header,data)=rest.split_at(13);
            let len=|i| u32::from_le_bytes(header[i..i+4].try_into().unwrap()) as usize;
            let (a,data)=data.split_at(len(1));
            let (b,data)=data.split_at(len(5));
            let (trailer,data)=data.split_at(len(9));
            pairs.push((a,b,trailer,header[0]));
            rest=data;
        }
        let mut outputs=vec![0u8;pairs.len()];
        for pass in 0..2 {
            if pass==0 { compare_all(&pairs,&mut outputs); }
            else { measured_original_pairs(&pairs,&mut outputs); }
            assert!(outputs.iter().zip(&pairs).all(|(value,(_,_,_,expected))|value==expected));
        }
        println!("{} full original comparator calls",pairs.len());
    }
}
