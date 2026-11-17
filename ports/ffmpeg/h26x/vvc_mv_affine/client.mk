affine_test_dir := $(dir $(lastword $(MAKEFILE_LIST)))
affine_stock_symbols := get_mvf mv_scale no_backward_pred_flag set_mvf set_intra_mvf store_sb_mvs store_gpm_mvf store_mvf store_mv luma_mv_merge_mode luma_mv_merge_gpm sb_mv_merge_mode mvp mvp_ibc luma_mv_merge_ibc affine_mvp round_mv clip_mv update_hmvp
affine_stock_names := $(foreach f,$(affine_stock_symbols),-Dff_vvc_$(f)=stock_$(f))
affine_src := $(STOCK_SOURCE)/libavcodec/vvc/mvs.c

vvc-affine-client: $(affine_test_dir)client.c $(affine_test_dir)stock_client.c $(affine_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" -DSTOCK_MVS='"$(affine_src)"' $(affine_stock_names) -c "$(affine_test_dir)stock_client.c" -o vvc-affine-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-affine-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-affine-client.o vvc-affine-stock.o $(FF_EXTRALIBS))
