vmm_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
vmm_entry := get_mvf mv_scale no_backward_pred_flag set_mvf set_intra_mvf store_sb_mvs store_gpm_mvf store_mvf store_mv luma_mv_merge_mode luma_mv_merge_gpm sb_mv_merge_mode mvp mvp_ibc luma_mv_merge_ibc affine_mvp round_mv clip_mv update_hmvp
vmm_rename := $(foreach f,$(vmm_entry),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-mv-merge-probe: $(vmm_probe) $(STOCK_SOURCE)/libavcodec/vvc/mvs.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vmm_rename) -c "$(STOCK_SOURCE)/libavcodec/vvc/mvs.c" -o vvc-mv-merge-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-mv-merge-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-mv-merge-stock.o vvc-mv-merge-probe.o $(FF_EXTRALIBS))
