# Общая проверка ответа на платежи разной длины

[MarketShared](../../../../examples/fixed/MarketShared.json) добавляет к [MarketCompact](../../../../examples/fixed/MarketCompact.json) одну опцию `sharePayments` у пула. Код токенов одинаков. Для `transfer` и `transferFrom` сохраняются собственные селекторы, аргументы и адреса возврата. Общий участок выполняет CALL и проверяет успех, длину и значение ответа. Оптимизатор оценивает дополнительные переходы с учётом прогноза числа вызовов. Lean проверяет трассы каждого метода на окончательных байтах.

| Сборка | Размер runtime пула | Развёртывание пула | Все четыре развёртывания | 59 вызовов | Итого |
|---|---:|---:|---:|---:|---:|
| MarketCompact | 995 | 337 611 | 919 515 | 2 838 568 | 3 758 083 |
| MarketShared | 976 | 333 501 | 915 405 | 2 838 775 | 3 754 180 |

На [общей истории](../history.jsonl) экономия при создании составила 4 110 газа, расходы на вызовы выросли на 207. [Таблица](settings.tsv) включает восемь пар настроек внешних компиляторов, выбранных по [правилам основного сравнения](../README.md). Профиль подобран с учётом этой нагрузки. [Расход по операциям](gas.tsv) измерен в Anvil. Хеши образов, условия и версии инструментов перечислены в [inputs.json](inputs.json).

Подготовь три базовых пакета по [инструкции](../README.md#воспроизведение) и выполни из корня репозитория

```sh
python3 -B scripts/hence.py build examples/fixed/MarketShared.json .work/MarketShared --engine project --trust native
python3 -B scripts/hence.py verify examples/fixed/MarketShared.json .work/MarketShared --engine project --trust native
python3 -B bench/project_market.py .work/Market .work/MarketProfiled .work/MarketCompact --shared .work/MarketShared --check
```
