# Котировки с двумя последовательными чтениями ERC‑20

[ReserveQuotes](../../../examples/fixed/ReserveQuotes.lean) вычисляет котировку по формуле постоянного произведения с комиссией 0,3 %. Для `sellX` контракт сначала запрашивает `balanceOf` у X, затем у Y. Для `sellY` порядок обратный. Каждый запрос получает адрес самого клиента. Контракт только рассчитывает цену.

## Измерения на Cancun

| Лучшая сумма по компилятору | Байты создания / runtime | Развёртывание | Шесть вызовов | Всего |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 266 / 204 | 143 109 | 214 419 | 357 528 |
| Solar gas/1 | 305 / 222 | 147 453 | 214 728 | 362 181 |
| Lithe Prague | 350 / 271 | 157 929 | 216 213 | 374 142 |
| solc viaIR/1 | 486 / 309 | 167 823 | 215 322 | 383 145 |

[Квитанции по каждому входу](gas.json) показывают выигрыш Fixed относительно самого дешёвого альтернативного варианта на 4 344 газа при развёртывании, на 62 за каждый `sellX` и на 41 за каждый `sellY`. При резервах 997 и 1 000 003 в каждом направлении передавались 1, 10 001 и 1 000 002. В сумму входят данные транзакции. Создание токенов и пополнение резервов оплачены отдельно.

Оба метода используют один участок кода. После проверки селектора и размера calldata каждый передаёт свои номера слотов. Оба вызова `balanceOf` читают один и тот же аргумент из памяти. Первый ответ замещает только слово с селектором. Lean проверяет оба пути независимо по фактическим байтам. С параметром `--expected-calls 100000` компилятор выбирает отдельные тела и экономит на переходах во время вызова. Таблица показывает обычную сборку без прогноза.

## Что именно проверено

* [Стенд](../../remote_quotes.py) использует восемь настроек solc, восемь Solar и одну Lithe. Одинаковые пары образов измеряются один раз. solc и Solar компилируют [один исходник](../../fixed_profile/ReserveQuotes.sol). У solc отключены метаданные. [Lithe](../../fixed_profile/ReserveQuotes.lithe) генерирует код для Prague. На Cancun проверены только задействованные пути.
* Каждый замер начинается с холодного доступа. Проверены порядок обращений, адреса, calldata, возвращённые значения, одно чтение блокировки, отсутствие записи и событий. Оба дочерних вызова тратят по 2 273 газа. Ключ блокировки у Lithe равен 2, у остальных 0.
* Для создания использована каноническая длина аргументов. Fixed отклоняет лишний байт в конце, все эталонные сборки его принимают. Тесты конкурентов на Anvil не доказывают полную эквивалентность их кода.
* Для Fixed проверено создание и исполнение по DSL с семью вычислениями `native_decide`. В профиле `abi-only` допустимо любое 32-байтовое значение ответа. Завершение требует `Coverage.SupportedSeries`. Корректность балансов внешнего токена в этот сертификат не входит.

Отдельный сертификат `--link-token --funded` связывает оба чтения с конкретными байтами ERC‑20. При выполнении [условий на токены и окружение](../../../examples/fixed/README.md#достаточный-газ-для-вызовов-erc20) для успешного пути достаточно 14 530 газа на входе в `sellX` и 14 541 на входе в `sellY`. В отдельной проверке с суммой 257 и резервами 1 727 и 1 000 003 Anvil израсходовал внутри фрейма 14 515 и 14 526 газа соответственно. Базовая плата за транзакцию и стоимость calldata в эти числа не включены.

## Воспроизведение

```sh
python3 bench/toolchain.py
python3 scripts/hence.py build examples/fixed/ReserveQuotes.lean .work/ReserveQuotes --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/ReserveQuotes.lean .work/ReserveQuotes --engine fixed --trust native
python3 scripts/test_reserve_quotes_evm.py .work/ReserveQuotes
python3 bench/remote_quotes.py .work/ReserveQuotes --contract ReserveQuotes > .work/reserve-gas.json
cmp .work/reserve-gas.json bench/results/reserve_quotes/gas.json
python3 scripts/hence.py certify examples/fixed/ReserveQuotes.lean .work/ReserveCertificate --engine fixed --link-token --funded --trust native
cmp .work/ReserveQuotes/runtime.hex .work/ReserveCertificate/package/runtime.hex
python3 scripts/test_fixed_funding.py .work/ReserveCertificate
```
