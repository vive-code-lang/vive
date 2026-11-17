vvc_store_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc_store_funcs := mv_scale no_backward_pred_flag set_mvf set_intra_mvf store_sb_mvs store_gpm_mvf store_mvf store_mv luma_mv_merge_mode luma_mv_merge_gpm sb_mv_merge_mode mvp mvp_ibc luma_mv_merge_ibc affine_mvp round_mv clip_mv update_hmvp get_mvf
vvc_reference_names := $(foreach f,$(vvc_store_funcs),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-store-client: $(vvc_store_src) $(STOCK_SOURCE)/libavcodec/vvc/mvs.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_reference_names) -c "$(STOCK_SOURCE)/libavcodec/vvc/mvs.c" -o vvc-store-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-store-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-store-stock.o vvc-store-client.o $(FF_EXTRALIBS))
