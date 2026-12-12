# Lean EVM 反编译器网页

独立的 Lean HTTP 服务和浏览器阅读器。反编译算法、HIR、正式文本、证书和来源映射均由 [lean-evm-decompiler](https://github.com/evm-abstract-lab/lean-evm-decompiler) 生成。Lake 在 [lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json) 中固定依赖版本。

## 本机运行

使用 [lean-toolchain](lean-toolchain) 指定的 Lean 版本。运行下列命令后，直接打开 [返回 1 的字节码示例](http://127.0.0.1:8787/decompiler?source=0x60015f5260205ff3) 即可试用，不需要连接节点。网页资源编译进二进制文件，修改 [web](web) 后需要重新构建并重启。

```sh
lake build
.lake/build/bin/decompile-web
```

[首页](http://127.0.0.1:8787/) 默认查询主网 WETH9。按地址查询时，服务用系统的 `curl` 调用以太坊主网远程过程调用接口（JSON-RPC），默认节点为 `http://127.0.0.1:8545`。可通过 `ETH_RPC_URL` 指定其他节点，命令行接受监听 IPv4 地址和端口。

```sh
ETH_RPC_URL=http://127.0.0.1:8545 .lake/build/bin/decompile-web 127.0.0.1 8787
```

## 高级语言与来源

在「运行时字节码」中粘贴十六进制代码，或在地址查询结果下点击「查看同一区块的高级语言与来源」。地址查询先获取规范区块头，再以同一区块哈希和 `requireCanonical` 读取代码。若区块失效、原始字节或哈希不符，页面停止关联。

试用 [计算 3 + 2](http://127.0.0.1:8787/decompiler?source=0x60026003015f5360015ff3)。默认显示生成器的 `formal.reading`。

```text
return pack_bytes<uint8>((3 + 2))
```

[直接读取写入值的末两字节](http://127.0.0.1:8787/decompiler?source=0x346040526002605efd) 会显示下列经过证明的值表达式。

```text
revert slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 30, 2)
```

长程序中的 `mut buffer = hex""` 声明共享字节构造器。`overlay` 表达式直接给出旧值、起点和新字节。`buffer.view` 表示调用或日志在执行时使用的区间。正文默认占满宽度并保持原始行，长行可横向滚动。「自动换行」或 Alt+Z 在两种排版间切换。「来源」或 Alt+J 开关下方的指令抽屉，正文位置会保留。全屏时仍可使用这些控件。按 Esc 依次关闭语义卡、来源和全屏。

WETH9 的 `symbol()` 使用 `storage.bytes_length(evm.sload(1))` 表示字符串长度，`abi.dynamic_size(n)` 加上长度字和填充。Router02 的 `revert abi.error_copy(buffer, ascii"…")` 保留原有尾字节，`abi.error_words` 将消息按完整字写入。两者都按实际重读的游标计算返回窗口。

连续变量 `x3..x6` 包含首尾四个位置。`set x3..x6 = x7..x10` 表示按编号递增依次赋值，`uint256*4` 表示四个结果。正文中的单次引用可以展开到使用处。点击表达式能定位原指令，切换资源视图后会保留当前位置和当前选择。

点击「展开资源」查看同一程序的完整正式文本 `formal.text`。文件头指定执行上下文，`@gas` 中的各项按原执行顺序生效。`@inline` 标出计算发生的位置，`@use` 取用该局部值，`@frame` 记录错误帧各步骤的费用。浏览器按这些标记重放正文和源码区间，拒绝缺失、重复使用或跨行越界的引用。折叠只影响阅读，导出的 `.evm` 文件始终保留全部检查点和原始换行。完整 JSON 下载保留 Lean 输出的原始产物，省去 HTTP 计时外层，避免浏览器重写大整数。

- 点击返回值，在下方查看高层中间表示（HIR）指令、反汇编和原始字节。上例会关联程序计数器（PC）为 4 的 `ADD`。值的保守来源覆盖整个结果，尚未细分到每个子表达式。
- 点击 HIR、指令或任一原始字节，反向查看关联的高级位置。通过下方的关系筛选器选择直接操作、数据依赖或资源检查点。点击「查看对应 HIR 与证书行」查看记录。
- 位置采用左闭右开的 UTF-8 字节区间。阅读正文和完整文件各有独立的区间。展开资源后，各项费用可单独定位。表格按物理指令分行，`PUSH` 的立即数保留在同一行。完整 HIR 的每个字节槽都保存在下载的 JSON 中。

**保证范围**　正式产物采用 Osaka。默认 `evm64` 要求新调用的入口 gas 小于 2⁶⁴。选择「gas 不限」会在同一份输入上重建 `unrestricted` 版本。用地址查询时沿用先前的区块哈希。两种策略都保留逐步扣费和全部输入的语义证明。「已认证」对应固定提交的生产入口返回 `formal.status = certified`。浏览器检查输入、文本投影和引用范围，没有在浏览器内运行 Lean 内核。静态来源用于导航，保守关联可能包含额外来源，页面单独显示其状态。可重放的映射仍需与行为正确性分开验收。

[截断的 PUSH2](http://127.0.0.1:8787/decompiler?source=0x61ab) 只有两个真实字节。Osaka 给缺失的立即数补零，随后越过代码末尾并正常停止。页面显示 `stop`，展开资源可以看到这条 PUSH 的 3 gas。来源只指向真实的两个字节。

[缺少调用参数的示例](http://127.0.0.1:8787/decompiler?source=0xf1) 会保留 HIR、反汇编和原始字节，显示 `hir-only` 原因和 PC，并禁用正式文本导出。调用失败时仍可能有可观察的尝试事件，普通的栈下溢规则不足以验证此例。

[Router02](http://127.0.0.1:8787/decompiler?example=router02) 和 [WETH9](http://127.0.0.1:8787/decompiler?example=weth9) 使用固定核心提交中的测试字节码。两个链接直接打开完整高级语言、资源检查点和双向来源，不需要连接节点。原始字节码通过 POST 上传，不受地址栏长度限制。页面的产物生成耗时由后端测量，浏览器解析 JSON 和排版另需时间。

### 悬停查语义

将鼠标放在高级语言正文或完整文本里的具体词上，可以查看说明、形式规则、示例和当前语言版本的 Lean 定义。触屏可以轻点。键盘使用 F2 打开词条，左右方向键切换，Esc 关闭。点击代码仍能定位来源，提示不会进入复制或下载的文本。

例如 `overlay(hex"112233", 1, hex"ff")` 得到 `hex"11ff33"`。它返回新的字节串。写入点超过末尾时在空隙补零，写入空串时直接返回原值。`buffer = overlay(...)` 的赋值步骤才会替换当前绑定。词典按语言提交锁定，提交不匹配时停用提示，避免引用错误的语义。

### ABI 布局和本地签名候选

展开「ABI」可在选择器和参数位置间跳转。表格同时显示掩码、相对偏移、长度、步长和边界检查等依据。头部按 32 字节的字编号。推断的数组和元组字段是分析提示。正式文件中 `abi.head(i)`、`abi.element(data, i)` 和 `abi.field(base, i)` 的确切执行语义可悬停查看。

签名字典是可选的。服务启动时读取 `EVM_SIGNATURES_FILE`，默认使用 `$XDG_DATA_HOME/lean-evm-decompiler-web/PublicFunctionSignature.facts`，未配置数据目录时使用 `~/.local/share`。空字符串禁用。可直接指向 [Gigahorse 的有序签名表](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/PublicFunctionSignature.facts)。在已有的 Gigahorse 源码目录中选择该文件即可，无需向任何第三方发送字节码。

```sh
EVM_SIGNATURES_FILE=/path/to/gigahorse-toolchain/PublicFunctionSignature.facts \
  .lake/build/bin/decompile-web 127.0.0.1 8787
```

词典每行是小写四字节十六进制选择器、制表符和规范函数签名，按选择器升序排列。展开面板时网页才会发起同源查询，每批至多 64 个选择器。服务二分查找并重新计算每条候选的 Keccak 前四字节。多条签名可能共用一个选择器。歧义、证据冲突或无法按字对齐时，页面不补全类型。字典结果不参与正式语言、产物复核或下载。

### 入口条件和选择器导航

试用 [两条分支都已证明的程序](http://127.0.0.1:8787/decompiler?source=0x60606040526004361061000e57005b5f5ffd)。短输入执行 `revert`，长输入执行 `stop`。分支证书行依次列出入口、短输入分支和长输入分支。点击条件与两个分支即可分别定位对应的源指令。展开资源能看到各个表达式的附加费用，原生 EVM 操作仍按其语义计费。

WETH9 已能生成完整的高级程序。若其他合约只有入口和选择器前缀通过检查，页面会显示已验证的长度判断、后继位置及可用的选择器表。点击比较位置或目标可查看原始 HIR、反汇编和字节。

## 地址分析视图

[地址查询](http://127.0.0.1:8787/?address=0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2&view=ssa) 提供高亮伪代码、源顺序及静态单赋值（SSA）三个标签页。它们分别对应 `--reading`、`--source-order`、`--ssa`，均未通过高级语言认证。从地址分析进入高级语言时会沿用所选入口 gas 策略。此后单独切换高级语言的策略不会更改上一次 HIR 查询。

标签页分别保存折叠状态，「复制代码」复制该视图的全文。行号旁箭头支持 Enter 和空格。阅读上下文允许选择入口 gas 小于 2^64 或不限制入口 gas。内存分析允许选择自适应或完整调用上下文。页面标明分析状态、已处理的上下文、可直接恢复的内存读取以及预算限制。视图缓存按原始字节码、阅读上下文和内存分析模式区分，命中时显示首次分析耗时。计时不含 RPC 取码和页面绘制。

## HTTP 接口

| 请求 | 结果 |
| --- | --- |
| `GET /api/decompile?address=0x…&context=evm64&detail=adaptive` | 规范区块、原始代码、三个阅读视图和分析状态。可选 `context=unrestricted`、`detail=contextual` |
| `POST /api/artifact` | 请求正文为带 `0x` 前缀的小写十六进制字符串，最多 49,152 个代码字节 |
| `GET /api/artifact?source=0x60015f5260205ff3` | 适用于短样例。较长的十六进制输入请使用 POST |
| `GET /api/artifact?address=0x…&blockHash=0x…` | 重新读取指定规范区块的运行时代码，生成同一接口的正式产物 |

三种产物请求都接受可选参数 `context=evm64` 或 `context=unrestricted`。后端在 `versions.profile` 和正式文件首行记录所选项。超过安全整数范围的 gas 上限使用十进制字符串。若入口有限，页面会标明可证明无法支付扩展费用的非空常量区间数，是否执行到该位置取决于实际输入。

产物接口返回 `analysisMs` 和 `artifact`。短样例也可直接从命令行请求。

```sh
curl -fsS -H 'Content-Type: text/plain' --data-binary '0x60015f5260205ff3' \
  http://127.0.0.1:8787/api/artifact
```

## 本地复核与测试

`lake test` 检查 RPC 固定区块、缓存隔离和阅读渲染。命令行工具来自同一固定依赖版本。构建该工具时给 C 编译器提供依赖库中的启动头文件路径。

```sh
lake build
lake test
core="$PWD/.lake/packages/lean_evm_decompiler"
CPATH="$core" lake build @lean_evm_decompiler/decompile
cli="$core/.lake/build/bin/decompile"
```

下载「返回 1」的完整正式文本和 JSON 后，分别保存为 `result.evm` 和 `result.json`，运行下列命令。复核自己的合约时请使用独立取得的原始字节码。

```sh
"$cli" verify-text result.evm --source 0x60015f5260205ff3
"$cli" verify result.json --source 0x60015f5260205ff3
```

[浏览器测试](Tests/browser/viewer.test.mjs) 使用本地模拟节点、实际 Lean 服务和 Chromium，覆盖 WETH9、Router02、正式文件的字节一致性、来源双向导航、错误回退和窄屏布局。运行前完成上述构建。已有 Chromium 时可跳过安装步骤，在测试命令前设置 `CHROMIUM_PATH`。

```sh
cd Tests/browser
npm ci
npx playwright-core install --only-shell chromium
npm test
```

## 部署

[用户级 systemd 单元](deploy/lean-evm-viewer.service) 默认仅监听本机。根据需要在 `~/.config/lean-evm-decompiler/viewer.env` 设置 `DECOMPILER_BIND`、`DECOMPILER_PORT` 或 `ETH_RPC_URL`。重新部署后执行 `systemctl --user restart lean-evm-viewer`。

```sh
install -Dm755 .lake/build/bin/decompile-web ~/.local/bin/decompile-web
install -Dm644 deploy/lean-evm-viewer.service ~/.config/systemd/user/lean-evm-viewer.service
systemctl --user daemon-reload
systemctl --user enable --now lean-evm-viewer
```
