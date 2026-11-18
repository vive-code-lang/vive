"""Exercise the four vendor layouts, mode-dependent defaults and MP2 VBR."""
CASES = [
    (fmt, rate, channels, 1000, 0, 7, 139, 2, 0)
    for fmt in ('s16','s16p','flt','fltp') for rate in (22050,44100) for channels in (1,2)
] + [
    ('s16p',48000,2,48000,0,3,0,1,0,'mode','mono','psymodel','2','energy_levels','1','error_protection','1','copyright','1','original','1'),
    ('fltp',32000,2,1000,128000,5,111,0,0,'flags','+qscale','global_quality','590','mode','joint_stereo'),
    ('s16',44100,2,44100,128000,5,0,0,2), ('s16p',44100,2,44100,127000,4,0,0,0),
    ('flt',44100,1,1000,128000,0,0,0,0), ('flt',16000,1,1000,0,2,145,0,0,'mode','dual_channel'),
]
CLI = [(44100,1,'s16p',[],0), (48000,2,'flt',['-b:a','192k','-error_protection','1'],0),
       (22050,2,'fltp',['-q:a','4','-mode','joint_stereo'],0)]
