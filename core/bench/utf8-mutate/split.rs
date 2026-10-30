mod text_cases;

fn split(input:&[u8],extra:usize,cut:usize,denied:usize)->(usize,Option<Vec<u8>>) {
    let Ok(source)=std::str::from_utf8(input) else {return (0,None)};
    let mut attempts=0;
    let mut allocate=|| {let i=attempts;attempts+=1;i!=denied};
    if !source.is_empty() && !allocate() {return (attempts,None);}
    let mut left=source.to_owned();
    let Some(capacity)=left.len().checked_add(extra) else {return (attempts,None)};
    if capacity>isize::MAX as usize {return (attempts,None);}
    if capacity.div_ceil(8)>left.capacity().div_ceil(8) && !allocate() {return (attempts,None);}
    left.try_reserve_exact(extra).unwrap();
    let backing=left.as_ptr();
    let (tag,right)=if !left.is_char_boundary(cut) || (cut<left.len() && !allocate()) {
        (1,String::new())
    } else {
        (0,left.split_off(cut))
    };
    assert_eq!(left.as_ptr(),backing);
    let mut frame=Vec::new();
    for field in [tag,left.len(),right.len(),right.capacity(),cut,left.len()+right.len(),left.capacity(),extra] {
        frame.extend_from_slice(&(field as u64).to_le_bytes());
    }
    frame.extend_from_slice(left.as_bytes());
    frame.extend_from_slice(right.as_bytes());
    (attempts,Some(frame))
}

fn main() {
    text_cases::run(|[extra,_,cut,denied],raw|split(raw,extra as usize,cut as usize,denied as usize));
}
