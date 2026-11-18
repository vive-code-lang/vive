vcu_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vcu_api := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vcu_private := $(foreach n,$(vcu_api),-Dff_vvc_$(n)=ref_ff_vvc_$(n))
vcu_bins := -Dff_vvc_cu_skip_flag=test_vcu_skip -Dff_vvc_pred_mode_flag=test_vcu_mode -Dff_vvc_pred_mode_ibc_flag=test_vcu_ibc -Dff_vvc_pred_mode_plt_flag=test_vcu_palette

vvc-coding-client: $(vcu_client) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(SRC_PATH)/libavcodec/vvc/ctu.c vive_vcu_test_prediction.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H $(vcu_bins) -c "$(SRC_PATH)/libavcodec/vvc/ctu.c" -o vcu-actual.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DVVC_STOCK_CTU='"$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -DHAVE_AV_CONFIG_H $(vcu_private) $(vcu_bins) -c "$<" -o vcu-client.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I"$(VIVE_RUNTIME)" -include "$(dir $(vcu_client))test_prediction.h" -c vive_vcu_test_prediction.c -o vcu-mode.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vcu-actual.o vcu-client.o vcu-mode.o $(FF_EXTRALIBS))
