fn chunk<const N:usize>(data:&[u8], at:u64)->Option<&[u8;N]> {
    data.get(at as usize..)?.first_chunk()
}
fn be32(bytes:&[u8], pos:usize)->u64 {
    u32::from_be_bytes(bytes[pos..pos+4].try_into().unwrap()) as u64
}
pub fn apng_control(data:&[u8],base:u64,w:u64,h:u64,default_image:u64)->Option<()> {
    let a=chunk::<16>(data,base.wrapping_add(4))?;
    let (fw,fh,x,y)=(be32(a,0),be32(a,4),be32(a,8),be32(a,12));
    if fw==0 || fw>w || fh==0 || fh>h || x>w-fw || y>h-fh {return None}
    if default_image!=0 && (fw!=w || fh!=h){return None}
    let ops=chunk::<2>(data,base.wrapping_add(24))?;
    (ops[0]<=2 && ops[1]<=1).then_some(())
}
pub fn mov_stsc(data:&[u8],index:u64)->Option<(u64,u64)> {
    let row=chunk::<12>(data,index.wrapping_mul(12).wrapping_add(8))?;
    let (first,samples,desc)=(be32(row,0),be32(row,4),be32(row,8));
    (first!=0 && samples!=0 && desc==1).then_some((first,samples))
}
pub fn opus_head(data:&[u8],at:u64,size:u64)->Option<(u64,u64,u64,u64)> {
    if size!=19{return None}
    let row=chunk::<19>(data,at)?;
    let channels=row[9];
    if &row[..8]!=b"OpusHead" || row[8]!=1 || !(1..=2).contains(&channels) || row[18]!=0{return None}
    let skip=u16::from_le_bytes([row[10],row[11]]);
    let rate=u32::from_le_bytes(row[12..16].try_into().unwrap());
    let gain=i16::from_le_bytes([row[16],row[17]]);
    Some((channels as u64,skip as u64,rate as u64,gain as i64 as u64))
}
