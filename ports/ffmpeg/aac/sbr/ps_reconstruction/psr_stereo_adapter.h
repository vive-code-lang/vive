/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool PSR(prior_matrix)(uint64_t handle, uint64_t matrix, uint64_t old_env, uint64_t wide, uint64_t changed)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    INTFLOAT (*const h[])[PS_MAX_NUM_ENV + 1][PS_MAX_NR_IIDICC] = { ps->H11, ps->H12, ps->H21, ps->H22 };
    return PSR_ROOT(prior_matrix)((uint8_t *)h[matrix], sizeof(ps->H11), old_env, wide, changed, HAVE_BIGENDIAN);
}

bool PSR(make_matrix)(uint64_t handle, uint64_t env, uint64_t wide, uint64_t bands,
                      uint64_t phases, uint64_t quant, uint64_t book)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    PSCommonContext *c = &ps->common;
    const INTFLOAT (*lut)[8][4] = book ? HB : HA;
    return PSR_ROOT(make_matrix)(PSR_INPUT(c->iid_par[env]), PSR_INPUT(c->icc_par[env]),
        PSR_INPUT(c->ipd_par[env]), PSR_INPUT(c->opd_par[env]), (const uint8_t *)lut, sizeof(HA),
        PSR_INPUT(pd_re_smooth), PSR_INPUT(pd_im_smooth),
        PSR_BUFFER(ps->H11), PSR_BUFFER(ps->H12), PSR_BUFFER(ps->H21), PSR_BUFFER(ps->H22),
        PSR_BUFFER(ps->ipd_hist), PSR_BUFFER(ps->opd_hist),
        env, wide, bands, phases, quant, c->nr_iid_par, c->nr_icc_par, c->nr_ipdopd_par, HAVE_BIGENDIAN);
}

bool PSR(apply_matrix)(uint64_t handle, uint64_t env, uint64_t first, uint64_t count, uint64_t wide, uint64_t enabled)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    LOCAL_ALIGNED_16(INTFLOAT, h, [2], [4]);
    LOCAL_ALIGNED_16(INTFLOAT, step, [2], [4]);
    return PSR_ROOT(apply_matrix)((uintptr_t)&ps->dsp, PSR_BUFFER(ps->Lbuf), PSR_BUFFER(ps->Rbuf),
        (uint8_t *)h, 2 * sizeof(*h), (uint8_t *)step, 2 * sizeof(*step),
        PSR_INPUT(ps->H11), PSR_INPUT(ps->H12), PSR_INPUT(ps->H21), PSR_INPUT(ps->H22),
        psr_maps[wide].data, psr_maps[wide].size, env, first, count, wide, enabled, HAVE_BIGENDIAN);
}

bool PSR(interpolate)(uint64_t handle, uint8_t *left, size_t left_size, uint8_t *right, size_t right_size,
                      const uint8_t *h, size_t h_size, const uint8_t *step, size_t step_size,
                      uint64_t enabled, uint64_t count)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    dsp->stereo_interpolate[enabled]((INTFLOAT (*)[2])left, (INTFLOAT (*)[2])right,
                                    (INTFLOAT (*)[4])h, (INTFLOAT (*)[4])step, count);
    return true;
}

bool PSR(mix_stereo)(uint64_t handle)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    PSCommonContext *c = &ps->common;
    return PSR_ROOT(stereo)(handle, PSR_INPUT(c->border_position),
        PSR_BUFFER(ps->ipd_hist), PSR_BUFFER(ps->opd_hist), c->num_env, c->num_env_old,
        c->is34bands, c->is34bands_old, c->enable_ipdopd, c->iid_quant, c->icc_mode, HAVE_BIGENDIAN);
}
