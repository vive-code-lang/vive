/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_side_light_level(uint64_t data, uint64_t *max_content, uint64_t *max_average)
{
    const AVContentLightMetadata *p = (const AVContentLightMetadata *)(uintptr_t)data;
    *max_content = p->MaxCLL;
    *max_average = p->MaxFALL;
    return true;
}

bool ff_vive_side_master_flags(uint64_t data, uint64_t *has_primaries, uint64_t *has_luminance)
{
    const AVMasteringDisplayMetadata *p = (const AVMasteringDisplayMetadata *)(uintptr_t)data;
    *has_primaries = p->has_primaries;
    *has_luminance = p->has_luminance;
    return true;
}

bool ff_vive_side_master_primaries(uint64_t data, uint64_t *redxn, uint64_t *redxd, uint64_t *redyn, uint64_t *redyd, uint64_t *greenxn, uint64_t *greenxd, uint64_t *greenyn, uint64_t *greenyd, uint64_t *bluexn, uint64_t *bluexd, uint64_t *blueyn, uint64_t *blueyd, uint64_t *whitexn, uint64_t *whitexd, uint64_t *whiteyn, uint64_t *whiteyd)
{
    const AVMasteringDisplayMetadata *p = (const AVMasteringDisplayMetadata *)(uintptr_t)data;
    *redxn = (p->display_primaries[0][0]).num; *redxd = (p->display_primaries[0][0]).den;
    *redyn = (p->display_primaries[0][1]).num; *redyd = (p->display_primaries[0][1]).den;
    *greenxn = (p->display_primaries[1][0]).num; *greenxd = (p->display_primaries[1][0]).den;
    *greenyn = (p->display_primaries[1][1]).num; *greenyd = (p->display_primaries[1][1]).den;
    *bluexn = (p->display_primaries[2][0]).num; *bluexd = (p->display_primaries[2][0]).den;
    *blueyn = (p->display_primaries[2][1]).num; *blueyd = (p->display_primaries[2][1]).den;
    *whitexn = (p->white_point[0]).num; *whitexd = (p->white_point[0]).den;
    *whiteyn = (p->white_point[1]).num; *whiteyd = (p->white_point[1]).den;
    return true;
}

bool ff_vive_side_master_luminance(uint64_t data, uint64_t *min_luminancen, uint64_t *min_luminanced, uint64_t *max_luminancen, uint64_t *max_luminanced)
{
    const AVMasteringDisplayMetadata *p = (const AVMasteringDisplayMetadata *)(uintptr_t)data;
    *min_luminancen = (p->min_luminance).num; *min_luminanced = (p->min_luminance).den;
    *max_luminancen = (p->max_luminance).num; *max_luminanced = (p->max_luminance).den;
    return true;
}

bool ff_vive_side_ambient(uint64_t data, uint64_t *ambient_illuminancen, uint64_t *ambient_illuminanced, uint64_t *ambient_light_xn, uint64_t *ambient_light_xd, uint64_t *ambient_light_yn, uint64_t *ambient_light_yd)
{
    const AVAmbientViewingEnvironment *p = (const AVAmbientViewingEnvironment *)(uintptr_t)data;
    *ambient_illuminancen = (p->ambient_illuminance).num; *ambient_illuminanced = (p->ambient_illuminance).den;
    *ambient_light_xn = (p->ambient_light_x).num; *ambient_light_xd = (p->ambient_light_x).den;
    *ambient_light_yn = (p->ambient_light_y).num; *ambient_light_yd = (p->ambient_light_y).den;
    return true;
}

bool ff_vive_side_stereo_signals(uint64_t data, uint64_t *kind, uint64_t *invert, uint64_t *view, uint64_t *eye)
{
    const AVStereo3D *p = (const AVStereo3D *)(uintptr_t)data;
    *kind = (uintptr_t)av_stereo3d_type_name(p->type);
    *invert = p->flags & AV_STEREO3D_FLAG_INVERT;
    *view = (uintptr_t)av_stereo3d_view_name(p->view);
    *eye = (uintptr_t)av_stereo3d_primary_eye_name(p->primary_eye);
    return true;
}

bool ff_vive_side_stereo_geometry(uint64_t data, uint64_t *baseline, uint64_t *horizontal_disparity_adjustmentn, uint64_t *horizontal_disparity_adjustmentd, uint64_t *horizontal_field_of_viewn, uint64_t *horizontal_field_of_viewd)
{
    const AVStereo3D *p = (const AVStereo3D *)(uintptr_t)data;
    *baseline = p->baseline;
    *horizontal_disparity_adjustmentn = (p->horizontal_disparity_adjustment).num; *horizontal_disparity_adjustmentd = (p->horizontal_disparity_adjustment).den;
    *horizontal_field_of_viewn = (p->horizontal_field_of_view).num; *horizontal_field_of_viewd = (p->horizontal_field_of_view).den;
    return true;
}

bool ff_vive_side_spherical(uint64_t data, uint64_t *name, uint64_t *cube, uint64_t *tile, uint64_t *yaw, uint64_t *pitch, uint64_t *roll)
{
    const AVSphericalMapping *p = (const AVSphericalMapping *)(uintptr_t)data;
    *name = (uintptr_t)av_spherical_projection_name(p->projection);
    *cube = p->projection == AV_SPHERICAL_CUBEMAP;
    *tile = p->projection == AV_SPHERICAL_EQUIRECTANGULAR_TILE;
    *yaw = p->yaw;
    *pitch = p->pitch;
    *roll = p->roll;
    return true;
}

bool ff_vive_side_spherical_padding(uint64_t data, uint64_t *padding)
{
    const AVSphericalMapping *p = (const AVSphericalMapping *)(uintptr_t)data;
    *padding = p->padding;
    return true;
}

bool ff_vive_side_dovi_config(uint64_t data, uint64_t *dv_version_major, uint64_t *dv_version_minor, uint64_t *dv_profile, uint64_t *dv_level, uint64_t *rpu_present_flag, uint64_t *el_present_flag, uint64_t *bl_present_flag, uint64_t *dv_bl_signal_compatibility_id)
{
    const AVDOVIDecoderConfigurationRecord *p = (const AVDOVIDecoderConfigurationRecord *)(uintptr_t)data;
    *dv_version_major = p->dv_version_major;
    *dv_version_minor = p->dv_version_minor;
    *dv_profile = p->dv_profile;
    *dv_level = p->dv_level;
    *rpu_present_flag = p->rpu_present_flag;
    *el_present_flag = p->el_present_flag;
    *bl_present_flag = p->bl_present_flag;
    *dv_bl_signal_compatibility_id = p->dv_bl_signal_compatibility_id;
    return true;
}

bool ff_vive_side_dovi_compression(uint64_t data, uint64_t *dv_md_compression)
{
    const AVDOVIDecoderConfigurationRecord *p = (const AVDOVIDecoderConfigurationRecord *)(uintptr_t)data;
    *dv_md_compression = p->dv_md_compression;
    return true;
}

bool ff_vive_side_cpb(uint64_t data, uint64_t *max_bitrate, uint64_t *min_bitrate, uint64_t *avg_bitrate, uint64_t *buffer_size, uint64_t *vbv_delay)
{
    const AVCPBProperties *p = (const AVCPBProperties *)(uintptr_t)data;
    *max_bitrate = p->max_bitrate;
    *min_bitrate = p->min_bitrate;
    *avg_bitrate = p->avg_bitrate;
    *buffer_size = p->buffer_size;
    *vbv_delay = p->vbv_delay;
    return true;
}
