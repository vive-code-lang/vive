fn field(b:&[u8],max:u64,follows:bool,at:&mut usize,effect:&mut u64)->Option<u64>{
    while b.get(*at).is_some_and(|c|*c==32 || (9..=13).contains(c)){*at+=1}
    let c=b.get(*at).copied().unwrap_or(0);if c==0{*effect=1;return None}
    let neg=c==b'-';if neg || c==b'+'{*at+=1}
    if !b.get(*at).is_some_and(u8::is_ascii_digit){return None}
    let(mut v,mut overflow)=(0u64,false);
    while let Some(c)=b.get(*at).filter(|c|c.is_ascii_digit()){let d=(c-b'0') as u64;*at+=1;
        if v>max/10 || (v==max/10 && d>max%10){overflow=true}if !overflow{v=v*10+d}}
    if overflow{v=max;if !follows || b.get(*at).is_some_and(|c|*c!=0){*effect=2}}else if neg{v=v.wrapping_neg()&max}
    Some(v as u32 as i32 as i64 as u64)
}
fn clock(b:&[u8],max:u64,probe:bool,effect:&mut u64)->Option<(u64,u64,usize)>{
    let mut at=0;let mut stamp=[0u64;2];let mut width=[0;2];let separators=b"::.,::.";
    for i in 0..8{let start=at;let v=field(b,max,i!=7 || probe,&mut at,effect)?;let side=i/4;
        if i%4==3{width[side]=at-start;let scale=match width[side]{1=>100,2=>10,_=>1};stamp[side]=stamp[side].wrapping_mul(1000).wrapping_add(v.wrapping_mul(scale))}
        else{stamp[side]=stamp[side].wrapping_mul(60).wrapping_add(v)}
        if i<7{if b.get(at)!=Some(&separators[i]){return None}at+=1}
    }
    if !probe && width.iter().any(|n|*n>3){return None}Some((stamp[0],stamp[1].wrapping_sub(stamp[0]) as u32 as i32 as i64 as u64,at))
}
