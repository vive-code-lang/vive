"""Cover native planar inputs, rate control, gapless side data and draining."""
CASES = [
    (fmt,rate,ch,tb,128000,8,137,pts,0)
    for fmt in ('s16p','s32p','fltp') for rate,ch,tb,pts in [(44100,2,44100,0),(24000,1,1000,2),(11025,1,90000,1)]
] + [
    ('fltp',48000,2,1000,0,9,17,0,0,'flags','+qscale','global_quality','354','compression_level','4','joint_stereo','0','reservoir','0','copyright','1','original','0'),
    ('s32p',32000,2,32000,112000,8,0,0,0,'abr','1','cutoff','9000','compression_level','9'),
    ('s16p',44100,1,1000,0,0,0,1,0), ('fltp',8000,1,8000,16000,1,5,0,0),
    ('s16p',44100,2,44100,128000,9,0,0,2), ('s16p',12345,2,12345,128000,2,0,0,0),
    ('s32p',44100,2,1000,0,33,1,2,0,'flags','+qscale','global_quality','1'),
]
CLI = [(44100,2,'s32p',['-b:a','128k'],0), (48000,2,'fltp',['-q:a','3','-joint_stereo','0'],0),
       (22050,1,'s16p',['-b:a','64k','-abr','1'],0), (8000,1,'fltp',['-b:a','16k','-reservoir','0'],0)]
